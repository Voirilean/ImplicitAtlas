import ImplicitAtlas.Impl.Full.MC.StableManifold.Proof

/-!
# Local defining equations for the stable set of a nondegenerate critical point

Near a critical point `p` the stable set of the ascending gradient flow is the zero set of a smooth
submersion with `dim X - ind p` components.  The graph is given by the local stable manifold
theorem; monotonicity of `f` along the flow shows that orbits of nearby points of the stable set do
not leave the chart.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.MC.StableManifold (Ph en quad_bound en_decay en_nonneg norm_sq_le_en
  exists_eigenframe isGreatest_negative metric_fderiv_gradient)

attribute [local instance 2000] GradientFlowExistence.t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}

/-! ### Monotonicity along the flow -/

theorem hasDerivAt_along (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) (z : X)
    (s : ℝ) :
    HasDerivAt (fun t => f (F.act t z))
      (metric J (F.act s z) (MC.gradient J f (F.act s z)) (MC.gradient J f (F.act s z))) s := by
  haveI := M.symp.manifold
  have h1 := F.solves z s
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (F.act s z) :=
    (hf _).mdifferentiableAt (by exact_mod_cast le_top)
  have h2 := HasMFDerivAt.comp s hfd.hasMFDerivAt h1.1.hasMFDerivAt
  have h3 := (hasMFDerivAt_iff_hasFDerivAt.1 h2).hasDerivAt
  rw [gradient_spec J f]
  refine h3.congr_deriv ?_
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (F.act s z)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t z) s (1 : ℝ)) = _
  rw [h1.2]

theorem crit_iff (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) (p : X) :
    p ∈ criticalLocus E f ↔ ∀ t, F.act t p = p :=
  ((GradientFlowExistence.proved E X M).1 J f hf).2.2.2 F p

theorem not_crit_act (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) {z : X}
    (hz : z ∉ criticalLocus E f) (s : ℝ) : F.act s z ∉ criticalLocus E f := by
  intro h
  have hfix := (crit_iff hf F _).1 h
  have h1 : F.act (-s) (F.act s z) = z := by rw [← F.compose, neg_add_cancel, F.initial]
  rw [hfix] at h1
  rw [h1] at h
  exact hz h

theorem strictMono_along (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) {z : X}
    (hz : z ∉ criticalLocus E f) : StrictMono (fun t => f (F.act t z)) := by
  haveI := M.symp.manifold
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.finite
  refine strictMono_of_deriv_pos fun s => ?_
  rw [(hasDerivAt_along hf F z s).deriv]
  refine metric_pos J _ _ fun h => ?_
  exact not_crit_act hf F hz s ((mem_criticalLocus_iff M J f hf _).2 h)

theorem mono_along (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) (z : X) :
    Monotone (fun t => f (F.act t z)) := by
  refine monotone_of_deriv_nonneg (fun s => (hasDerivAt_along hf F z s).differentiableAt)
    fun s => ?_
  rw [(hasDerivAt_along hf F z s).deriv]
  by_cases h : MC.gradient J f (F.act s z) = 0
  · rw [h]
    refine le_of_eq ?_
    unfold metric
    exact (LinearMap.BilinForm.zero_left _).symm
  · exact (metric_pos J _ _ h).le

theorem le_of_stable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) {p z : X}
    (hz : z ∈ stable F p) (t : ℝ) : f (F.act t z) ≤ f p :=
  (mono_along hf F z).ge_of_tendsto ((hf.continuous.tendsto p).comp hz) t

theorem stable_act (F : GradientFlow J f) (p y : X) (s : ℝ) :
    F.act s y ∈ stable F p ↔ y ∈ stable F p := by
  change Tendsto (fun t => F.act t (F.act s y)) atTop (𝓝 p) ↔
    Tendsto (fun t => F.act t y) atTop (𝓝 p)
  constructor
  · intro h
    refine (h.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr fun t => ?_
    show F.act (t + -s) (F.act s y) = F.act t y
    rw [← F.compose, neg_add_cancel_right]
  · intro h
    refine (h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).congr fun t => ?_
    exact F.compose t s y

theorem continuous_curve (F : GradientFlow J f) (z : X) : Continuous fun t => F.act t z :=
  F.smooth.continuous.comp (continuous_id.prod_mk continuous_const)

theorem contMDiff_act (F : GradientFlow J f) (t : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F.act t) :=
  F.smooth.comp (contMDiff_const.prod_mk contMDiff_id)

/-- Orbits of points of the stable set which start close to `p` stay close to `p`. -/
theorem trapping (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (F : GradientFlow J f) (p : X)
    (K V : Set X) (hK : IsCompact K) (hV : IsOpen V) (hpV : p ∈ V) (hVK : V ⊆ K)
    (hcrit : ∀ z ∈ K, z ∈ criticalLocus E f → z = p) :
    ∃ N : Set X, IsOpen N ∧ p ∈ N ∧ N ⊆ V ∧
      ∀ y ∈ N, y ∈ stable F p → ∀ t, 0 ≤ t → F.act t y ∈ V := by
  haveI := M.hausdorff
  have hS : IsCompact (K ∩ Vᶜ) := hK.inter_right hV.isClosed_compl
  obtain ⟨η, hη, hgap⟩ : ∃ η > (0 : ℝ), ∀ z ∈ K ∩ Vᶜ, η ≤ f (F.act 1 z) - f z := by
    rcases (K ∩ Vᶜ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact absurd hz (Set.not_mem_empty z)⟩
    · obtain ⟨z0, hz0, hmin⟩ := hS.exists_isMinOn h
        ((hf.continuous.comp (contMDiff_act F 1).continuous).sub hf.continuous).continuousOn
      refine ⟨f (F.act 1 z0) - f z0, ?_, fun z hz => hmin hz⟩
      have hz0c : z0 ∉ criticalLocus E f := fun hc => hz0.2 ((hcrit z0 hz0.1 hc) ▸ hpV)
      have h1 := strictMono_along hf F hz0c zero_lt_one
      simp only [F.initial] at h1
      linarith
  refine ⟨V ∩ f ⁻¹' Ioi (f p - η), hV.inter (isOpen_Ioi.preimage hf.continuous), ⟨hpV, ?_⟩,
    inter_subset_left, ?_⟩
  · show f p - η < f p
    linarith
  intro y hy hys t ht
  by_contra hout
  obtain ⟨T, hT⟩ : ∃ T : Set ℝ, T = Icc 0 t ∩ (fun s => F.act s y) ⁻¹' Vᶜ := ⟨_, rfl⟩
  have hTc : IsClosed T := hT ▸ isClosed_Icc.inter
    (hV.isClosed_compl.preimage (continuous_curve F y))
  have hTne : T.Nonempty := ⟨t, hT ▸ ⟨⟨ht, le_rfl⟩, hout⟩⟩
  have hTb : BddBelow T := ⟨0, fun s hs => by rw [hT] at hs; exact hs.1.1⟩
  obtain ⟨s0, hs0def⟩ : ∃ s0, s0 = sInf T := ⟨_, rfl⟩
  have hmem : s0 ∈ Icc 0 t ∩ (fun s => F.act s y) ⁻¹' Vᶜ := by
    rw [← hT, hs0def]
    exact hTc.csInf_mem hTne hTb
  have hs0 : 0 < s0 := by
    rcases hmem.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : F.act s0 y ∈ Vᶜ := hmem.2
      rw [← h, F.initial] at h2
      exact h2 hy.1
  have hzK : F.act s0 y ∈ K := by
    have h1 : MapsTo (fun s => F.act s y) (Ioo 0 s0) K := by
      intro s hs
      refine hVK (by_contra fun h => ?_)
      have h2 : s ∈ T := hT ▸ ⟨⟨hs.1.le, hs.2.le.trans hmem.1.2⟩, h⟩
      exact absurd (hs0def ▸ csInf_le hTb h2) (not_le.2 hs.2)
    have h2 : s0 ∈ closure (Ioo (0 : ℝ) s0) := by
      rw [closure_Ioo hs0.ne]
      exact ⟨hs0.le, le_rfl⟩
    have h3 := map_mem_closure (continuous_curve F y) h2 h1
    rwa [hK.isClosed.closure_eq] at h3
  have hz : F.act s0 y ∈ K ∩ Vᶜ := ⟨hzK, hmem.2⟩
  have hfy : f y ≤ f (F.act s0 y) := by
    have h1 := mono_along hf F y hs0.le
    simp only [F.initial] at h1
    exact h1
  have hzs : F.act s0 y ∈ stable F p := (stable_act F p y s0).2 hys
  have hle := le_of_stable hf F hzs 1
  have h4 := hgap _ hz
  have hy2 : f p - η < f y := hy.2
  linarith

/-! ### The local defining equation -/

set_option maxHeartbeats 8000000 in
theorem local_defining (hM : IsMorse E f) (p : X) (hp : p ∈ criticalLocus E f)
    (F : GradientFlow J f) :
    ∃ m : ℕ, morseIndex E f p + m = Module.finrank ℝ E ∧
      ∃ (N : Set X) (G : X → (Fin m → ℝ)), IsOpen N ∧ p ∈ N ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) ∞ G N ∧
        (∀ y ∈ N, y ∈ stable F p ↔ G y = 0) ∧
        (∀ y ∈ N, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) G y)) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hM.1
  have hinj := hM.2 p hp
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) hd1
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = extChartAt 𝓘(ℝ, E) p p := ⟨_, rfl⟩
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hy0 : y0 ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hy0def]
    exact mem_extChartAt_target p
  have hq0 : (extChartAt 𝓘(ℝ, E) p).symm y0 = p := by
    rw [hy0def]
    exact (extChartAt 𝓘(ℝ, E) p).left_inv (mem_extChartAt_source p)
  have hgp : MC.gradient J f p = 0 := (mem_criticalLocus_iff M J f hf p).mp hp
  obtain ⟨g, hg⟩ : ∃ g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v w, g v w = metric J p v w := by
    refine ⟨LinearMap.mk₂ ℝ (fun v w => metric J p v w) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
    · intro a b c
      exact LinearMap.BilinForm.add_left _ _ _
    · intro r a b
      exact LinearMap.BilinForm.smul_left _ _ _
    · intro a b c
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (b + c)) = _
      rw [map_add]
      exact LinearMap.BilinForm.add_right _ _ _
    · intro r a b
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (r • b)) = _
      rw [map_smul]
      exact LinearMap.BilinForm.smul_right _ _ _
  obtain ⟨V, hVdef⟩ : ∃ V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x, V = MC.gradient J f := ⟨_, rfl⟩
  have hVs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    rw [hVdef]
    exact contMDiff_gradient M J f hf
  obtain ⟨A, hAdef⟩ : ∃ A : E →L[ℝ] E, A = fderiv ℝ (chartField V p) y0 := ⟨_, rfl⟩
  have hgA : ∀ v w, g (A v) w = hessian E f p v w := by
    intro v w
    rw [hg, hAdef, hVdef, hy0def]
    exact metric_fderiv_gradient M J f hf p hp v w
  have hHsym : ∀ v w, hessian E f p v w = hessian E f p w v := by
    intro v w
    have hgs : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (extChartAt 𝓘(ℝ, E) p).target :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
    have hg2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y0 :=
      ((hgs.contDiffAt (hopen.mem_nhds hy0)).fderiv_right (m := ∞)
        (by exact_mod_cast le_refl _)).differentiableAt hd1
    have h1 : ∀ᶠ y in 𝓝 y0, HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) y) y := by
      filter_upwards [hopen.mem_nhds hy0] with y hy
      exact ((hgs.contDiffAt (hopen.mem_nhds hy)).differentiableAt hd1).hasFDerivAt
    have h2 := second_derivative_symmetric_of_eventually h1 hg2.hasFDerivAt v w
    rw [hy0def] at h2
    exact h2
  have hgsym : ∀ v w, g v w = g w v := fun v w => by
    rw [hg, hg]
    exact metric_symm J p v w
  have hgpos : ∀ v, v ≠ 0 → 0 < g v v := fun v hv => by
    rw [hg]
    exact metric_pos J p v hv
  obtain ⟨k, m, a, b, L, ha, hb, hAL, hgL⟩ := exists_eigenframe g hgsym hgpos A.toLinearMap
    (fun v w => by
      change g (A v) w = g v (A w)
      rw [hgA, hgsym v, hgA, hHsym])
    (fun v v' h => by
      have h1 : hessian E f p v = hessian E f p v' := by
        refine ContinuousLinearMap.ext fun w => ?_
        rw [← hgA, ← hgA]
        exact congrArg (fun z => g z w) h
      exact hinj h1)
  have hH : ∀ z z' : Ph k m, hessian E f p (L z) (L z') =
      -(∑ i, a i * z.1 i * z'.1 i) + ∑ j, b j * z.2 j * z'.2 j := by
    intro z z'
    rw [← hgA]
    change g (A.toLinearMap (L z)) (L z') = _
    rw [hAL, hgL, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hHd : ∀ z : Ph k m, hessian E f p (L z) (L z) =
      -(∑ i, a i * z.1 i ^ 2) + ∑ j, b j * z.2 j ^ 2 := by
    intro z
    rw [hH]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hkg : IsGreatest (negativeDimensions E f p) k :=
    isGreatest_negative (fun v w => hessian E f p v w) k m a b ha hb L hHd
  have hkm : k + m = Module.finrank ℝ E := by
    rw [← L.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hind : morseIndex E f p = k := hkg.csSup_eq
  refine ⟨m, by rw [hind, hkm], ?_⟩
  -- the chart adapted to the splitting
  obtain ⟨vc, rc, hvc, hrc, hball, hvcV⟩ := exists_cutoff V hVs p
  rw [← hy0def] at hball hvcV
  obtain ⟨Lc, hLc⟩ : ∃ Lc : Ph k m ≃L[ℝ] E, ∀ z, Lc z = L z :=
    ⟨L.toContinuousLinearEquiv, fun _ => rfl⟩
  have haff : ContDiff ℝ ∞ fun u : Ph k m => y0 + Lc u := contDiff_const.add Lc.contDiff
  obtain ⟨U, hUdef⟩ : ∃ U : Set (Ph k m), U = {u | y0 + Lc u ∈ Metric.ball y0 rc} := ⟨_, rfl⟩
  have hUopen : IsOpen U := hUdef ▸ Metric.isOpen_ball.preimage haff.continuous
  have hU0 : (0 : Ph k m) ∈ U := by
    rw [hUdef]
    show y0 + Lc 0 ∈ Metric.ball y0 rc
    rw [map_zero, add_zero]
    exact Metric.mem_ball_self hrc
  obtain ⟨O, hOdef⟩ : ∃ O : Set X,
      O = (chartAt E p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' Metric.ball y0 rc := ⟨_, rfl⟩
  have hOopen : IsOpen O := by
    have h1 : ContinuousOn (extChartAt 𝓘(ℝ, E) p) (chartAt E p).source := by
      rw [← extChartAt_source 𝓘(ℝ, E)]
      exact continuousOn_extChartAt p
    exact hOdef ▸ h1.isOpen_inter_preimage (chartAt E p).open_source Metric.isOpen_ball
  obtain ⟨φ, hφdef⟩ : ∃ φ : Ph k m → X,
      φ = fun u => (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u) := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : X → Ph k m,
      κ = fun x => Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : Ph k m → Ph k m, W = fun u => Lc.symm (vc (y0 + Lc u)) := ⟨_, rfl⟩
  have hUball : ∀ u ∈ U, y0 + Lc u ∈ Metric.ball y0 rc := fun u hu => by
    rw [hUdef] at hu
    exact hu
  have hφv : ∀ u, φ u = (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u) := fun u => by rw [hφdef]
  have hφ0 : φ 0 = p := by rw [hφv, map_zero, add_zero, hq0]
  have hφ : ContMDiffOn 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) ∞ φ U := by
    rw [hφdef]
    exact (contMDiffOn_extChartAt_symm (n := ∞) p).comp haff.contMDiff.contMDiffOn
      fun u hu => hball (hUball u hu)
  have hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) ∞ κ O := by
    rw [hκdef, hOdef]
    have h1 : ContDiff ℝ ∞ fun y : E => Lc.symm (y - y0) :=
      Lc.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    exact h1.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (n := ∞) (x := p)).mono inter_subset_left)
  have hsrc : ∀ x ∈ O, x ∈ (extChartAt 𝓘(ℝ, E) p).source := fun x hx => by
    rw [hOdef] at hx
    rw [extChartAt_source]
    exact hx.1
  have hback : ∀ x, y0 + Lc (κ x) = extChartAt 𝓘(ℝ, E) p x := fun x => by
    rw [hκdef]
    simp
  have hκU : ∀ x ∈ O, κ x ∈ U := fun x hx => by
    rw [hUdef]
    show y0 + Lc (κ x) ∈ Metric.ball y0 rc
    rw [hback]
    rw [hOdef] at hx
    exact hx.2
  have hφκ : ∀ x ∈ O, φ (κ x) = x := fun x hx => by
    rw [hφv, hback]
    exact (extChartAt 𝓘(ℝ, E) p).left_inv (hsrc x hx)
  have hκφ : ∀ u ∈ U, κ (φ u) = u := fun u hu => by
    rw [hκdef, hφv]
    show Lc.symm (extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) - y0) = u
    rw [(extChartAt 𝓘(ℝ, E) p).right_inv (hball (hUball u hu)), add_sub_cancel_left,
      Lc.symm_apply_apply]
  have hφO : ∀ u ∈ U, φ u ∈ O := fun u hu => by
    have ht := hball (hUball u hu)
    rw [hOdef, hφv]
    constructor
    · rw [← extChartAt_source 𝓘(ℝ, E)]
      exact (extChartAt 𝓘(ℝ, E) p).map_target ht
    · show extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) ∈ Metric.ball y0 rc
      rw [(extChartAt 𝓘(ℝ, E) p).right_inv ht]
      exact hUball u hu
  have hpO : p ∈ O := hφ0 ▸ hφO 0 hU0
  have hκp : κ p = 0 := by
    have h1 := hκφ 0 hU0
    rwa [hφ0] at h1
  have hW : ContDiff ℝ ∞ W := by
    rw [hWdef]
    exact Lc.symm.contDiff.comp (hvc.comp haff)
  have hfield0 : chartField V p y0 = 0 := by
    rw [chartField_eq]
    have h1 : V ((extChartAt 𝓘(ℝ, E) p).symm y0) = 0 := by
      rw [hq0, hVdef]
      exact hgp
    rw [h1]
    exact map_zero _
  have hW0 : W 0 = 0 := by
    rw [hWdef]
    show Lc.symm (vc (y0 + Lc 0)) = 0
    rw [map_zero, add_zero, hvcV y0 (Metric.mem_ball_self hrc), hfield0, map_zero]
  have hDW : ∀ z : Ph k m, fderiv ℝ W 0 z = (fun i => -(a i) * z.1 i, fun j => b j * z.2 j) := by
    intro z
    have hvA : fderiv ℝ vc y0 = A := by
      rw [hAdef]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [Metric.ball_mem_nhds y0 hrc] with y hy using hvcV y hy
    have h1 : HasFDerivAt (fun u : Ph k m => y0 + Lc u) (Lc : Ph k m →L[ℝ] E) 0 :=
      (Lc : Ph k m →L[ℝ] E).hasFDerivAt.const_add y0
    have h2 : HasFDerivAt vc (fderiv ℝ vc y0) ((fun u : Ph k m => y0 + Lc u) 0) := by
      have e : (fun u : Ph k m => y0 + Lc u) 0 = y0 := by simp
      rw [e]
      exact ((hvc.differentiable hd1) y0).hasFDerivAt
    have h3 : HasFDerivAt W ((Lc.symm : E →L[ℝ] Ph k m).comp
        ((fderiv ℝ vc y0).comp (Lc : Ph k m →L[ℝ] E))) 0 := by
      rw [hWdef]
      exact (Lc.symm : E →L[ℝ] Ph k m).hasFDerivAt.comp 0 (h2.comp 0 h1)
    rw [h3.fderiv]
    change Lc.symm (fderiv ℝ vc y0 (Lc z)) = _
    have h4 : A (L z) = L (fun i => -(a i) * z.1 i, fun j => b j * z.2 j) := hAL z
    rw [hvA, hLc, h4, ← hLc, Lc.symm_apply_apply]
  -- the local stable manifold
  obtain ⟨D, hD⟩ : ∃ D : Ph k m →L[ℝ] Ph k m, D = fderiv ℝ W 0 := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Ph k m → Ph k m, R = fun z => W z - D z := ⟨_, rfl⟩
  have hR : ContDiff ℝ ∞ R := hRdef ▸ hW.sub D.contDiff
  have hR0 : R 0 = 0 := by rw [hRdef]; simp [hW0]
  have hDR : HasFDerivAt R (0 : Ph k m →L[ℝ] Ph k m) 0 := by
    have h1 : HasFDerivAt W D 0 := hD ▸ ((hW.differentiable hd1) 0).hasFDerivAt
    have h2 := h1.sub D.hasFDerivAt (x := (0 : Ph k m))
    rw [sub_self] at h2
    rw [hRdef]
    exact h2
  have hWR : ∀ z, W z = ((fun i => -(a i) * z.1 i), (fun j => b j * z.2 j)) + R z := by
    intro z
    rw [← hDW z, ← hD, hRdef]
    exact (add_sub_cancel _ _).symm
  obtain ⟨r, hr, h, hh, hh0, hDh, part1, ε, hε, part2⟩ :=
    StableLocal.proved k m a b ha hb R hR hR0 hDR.fderiv W hWR
  obtain ⟨c, hc, hca, -⟩ := StableLocal.exists_lower a b ha hb
  have hhd : HasFDerivAt h (0 : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) 0 :=
    hDh ▸ ((hh.differentiable hd1) 0).hasFDerivAt
  have hsmall : ∀ᶠ x in 𝓝 (0 : Fin k → ℝ), ‖h x‖ ≤ ‖x‖ := by
    have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hhd).def (c := 1) one_pos
    filter_upwards [h1] with x hx
    simpa [hh0] using hx
  have hgraph : Continuous fun x : Fin k → ℝ => ((x, h x) : Ph k m) :=
    continuous_id.prod_mk hh.continuous
  have hgraph0 : Tendsto (fun x : Fin k → ℝ => ((x, h x) : Ph k m)) (𝓝 0) (𝓝 0) := by
    have h1 := hgraph.tendsto 0
    rwa [hh0] at h1
  have hRsmall : ∀ᶠ z in 𝓝 (0 : Ph k m), ‖R z‖ ≤ c / (2 * (k + 1)) * ‖z‖ := by
    have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hDR).def
      (c := c / (2 * (k + 1))) (by positivity)
    filter_upwards [h1] with z hz
    simpa [hR0] using hz
  have hev : ∀ᶠ x in 𝓝 (0 : Fin k → ℝ), ‖x‖ < r ∧ ((x, h x) : Ph k m) ∈ U ∧ ‖h x‖ ≤ ‖x‖ ∧
      ‖R (x, h x)‖ ≤ c / (2 * (k + 1)) * ‖x‖ := by
    have h1 : ∀ᶠ x in 𝓝 (0 : Fin k → ℝ), ‖x‖ < r := by
      filter_upwards [Metric.ball_mem_nhds (0 : Fin k → ℝ) hr] with x hx
      exact mem_ball_zero_iff.1 hx
    filter_upwards [h1, hgraph0.eventually (hUopen.mem_nhds hU0), hsmall,
      hgraph0.eventually hRsmall] with x e1 e2 e3 e4
    refine ⟨e1, e2, e3, e4.trans_eq ?_⟩
    rw [Prod.norm_def, max_eq_left e3]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  -- a small compact neighbourhood free of other critical points
  have hZ : IsClosed (criticalLocus E f \ {p}) :=
    ((finite_criticalLocus M f hM).subset diff_subset).isClosed
  obtain ⟨s, hs, hsU⟩ : ∃ s > (0 : ℝ), ∀ u ∈ Metric.closedBall (0 : Ph k m) s,
      u ∈ U ∧ ‖u‖ < ε ∧ φ u ∉ criticalLocus E f \ {p} := by
    have h1 : ∀ᶠ u in 𝓝 (0 : Ph k m), u ∈ U ∧ ‖u‖ < ε ∧ φ u ∉ criticalLocus E f \ {p} := by
      have h2 : ContinuousAt φ 0 := (hφ.continuousOn).continuousAt (hUopen.mem_nhds hU0)
      have h3 : ∀ᶠ u in 𝓝 (0 : Ph k m), φ u ∉ criticalLocus E f \ {p} := by
        refine h2.eventually_mem (hZ.isOpen_compl.mem_nhds ?_)
        rw [hφ0]
        exact fun h => h.2 rfl
      have h4 : ∀ᶠ u in 𝓝 (0 : Ph k m), ‖u‖ < ε := by
        filter_upwards [Metric.ball_mem_nhds (0 : Ph k m) hε] with u hu
        exact mem_ball_zero_iff.1 hu
      filter_upwards [hUopen.mem_nhds hU0, h4, h3] with u e1 e2 e3
      exact ⟨e1, e2, e3⟩
    obtain ⟨s, hs, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
    exact ⟨s, hs, fun u hu => h hu⟩
  have hsU' : Metric.closedBall (0 : Ph k m) s ⊆ U := fun u hu => (hsU u hu).1
  obtain ⟨K, hKdef⟩ : ∃ K : Set X, K = φ '' Metric.closedBall (0 : Ph k m) s := ⟨_, rfl⟩
  have hK : IsCompact K := hKdef ▸
    (isCompact_closedBall (0 : Ph k m) s).image_of_continuousOn (hφ.continuousOn.mono hsU')
  obtain ⟨V0, hV0def⟩ : ∃ V0 : Set X, V0 = O ∩ κ ⁻¹' Metric.ball (0 : Ph k m) s := ⟨_, rfl⟩
  have hV0 : IsOpen V0 := hV0def ▸
    hκ.continuousOn.isOpen_inter_preimage hOopen Metric.isOpen_ball
  have hpV0 : p ∈ V0 := by
    rw [hV0def]
    refine ⟨hpO, ?_⟩
    show κ p ∈ Metric.ball (0 : Ph k m) s
    rw [hκp]
    exact Metric.mem_ball_self hs
  have hV0K : V0 ⊆ K := by
    intro y hy
    rw [hV0def] at hy
    rw [hKdef]
    exact ⟨κ y, Metric.ball_subset_closedBall hy.2, hφκ y hy.1⟩
  obtain ⟨N1, hN1, hpN1, hN1V, htrap⟩ := trapping hf F p K V0 hK hV0 hpV0 hV0K (by
    intro z hz hzc
    rw [hKdef] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    by_contra hne
    exact (hsU u hu).2.2 ⟨hzc, hne⟩)
  have hN1O : N1 ⊆ O := fun y hy => by
    have h1 := hN1V hy
    rw [hV0def] at h1
    exact h1.1
  have hxk : (0 : ℝ) < δ / (k + 1) := by positivity
  obtain ⟨N, hNdef⟩ : ∃ N : Set X,
      N = N1 ∩ κ ⁻¹' {u : Ph k m | ‖u.1‖ < δ / (k + 1)} := ⟨_, rfl⟩
  have hNopen : IsOpen N := hNdef ▸ (hκ.continuousOn.mono hN1O).isOpen_inter_preimage hN1
    (isOpen_lt continuous_fst.norm continuous_const)
  have hNN1 : N ⊆ N1 := hNdef ▸ inter_subset_left
  have hNO : N ⊆ O := hNN1.trans hN1O
  have hpN : p ∈ N := by
    rw [hNdef]
    refine ⟨hpN1, ?_⟩
    show ‖(κ p).1‖ < δ / (k + 1)
    rw [hκp]
    simpa using hxk
  have hq : ContDiff ℝ ∞ fun u : Ph k m => u.2 - h u.1 :=
    contDiff_snd.sub (hh.comp contDiff_fst)
  obtain ⟨G, hGdef⟩ : ∃ G : X → (Fin m → ℝ), G = fun y => (κ y).2 - h (κ y).1 := ⟨_, rfl⟩
  have hGs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) ∞ G O := by
    rw [hGdef]
    exact hq.contMDiff.comp_contMDiffOn hκ
  refine ⟨N, G, hNopen, hpN, hGs.mono hNO, ?_, ?_⟩
  · intro y hyN
    have hyO := hNO hyN
    constructor
    · intro hys
      have horb : ∀ t, 0 ≤ t → F.act t y ∈ O ∧ κ (F.act t y) ∈ Metric.ball (0 : Ph k m) s := by
        intro t ht
        have h1 := htrap y (hNN1 hyN) hys t ht
        rw [hV0def] at h1
        exact h1
      have hder : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => κ (F.act t y))
          (W (κ (F.act t y))) (Ici 0) t := by
        intro t ht
        have hO1 := (horb t ht).1
        have hch : F.act t y ∈ (chartAt E p).source := by
          rw [← extChartAt_source 𝓘(ℝ, E)]
          exact hsrc _ hO1
        have hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t y) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.act t y))) := by
          rw [hVdef]
          exact (gradientLine_iff M J f _).mp (F.solves y) t
        have hchart : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (F.act t y) :=
          (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hch).mdifferentiableAt hd1
        have h1 := (hasMFDerivAt_iff_hasFDerivAt.1
          (HasMFDerivAt.comp t hchart.hasMFDerivAt hcurve)).hasDerivAt
        have e1 : chartField V p (extChartAt 𝓘(ℝ, E) p (F.act t y)) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (F.act t y) (V (F.act t y)) := by
          rw [mfderiv_chart p _ hch, chartField_eq]
          have key : ∀ q q' : X, q = q' →
              tangentCoordChange 𝓘(ℝ, E) q p q (V q) =
                tangentCoordChange 𝓘(ℝ, E) q' p q' (V q') := by
            rintro q _ rfl
            rfl
          exact key _ _ ((extChartAt 𝓘(ℝ, E) p).left_inv (hsrc _ hO1))
        have h2 : HasDerivAt (fun t => extChartAt 𝓘(ℝ, E) p (F.act t y))
            (chartField V p (extChartAt 𝓘(ℝ, E) p (F.act t y))) t := by
          refine h1.congr_deriv ?_
          rw [e1]
          change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (F.act t y)
            ((1 : ℝ) • (show E from V (F.act t y))) = _
          rw [one_smul]
        have h3 : HasDerivAt (fun t => κ (F.act t y))
            (Lc.symm (chartField V p (extChartAt 𝓘(ℝ, E) p (F.act t y)))) t := by
          rw [hκdef]
          exact (Lc.symm : E →L[ℝ] Ph k m).hasFDerivAt.comp_hasDerivAt t (h2.sub_const y0)
        have e2 : Lc.symm (chartField V p (extChartAt 𝓘(ℝ, E) p (F.act t y))) =
            W (κ (F.act t y)) := by
          rw [hWdef]
          show _ = Lc.symm (vc (y0 + Lc (κ (F.act t y))))
          rw [hback, hvcV]
          rw [hOdef] at hO1
          exact hO1.2
        rw [e2] at h3
        exact h3.hasDerivWithinAt
      have h4 := part2 _ hder (fun t ht => by
        have h5 := (horb t ht).2
        exact (hsU _ (Metric.ball_subset_closedBall h5)).2.1)
      have h6 : (κ (F.act 0 y)).2 = h (κ (F.act 0 y)).1 := h4.2
      rw [F.initial] at h6
      rw [hGdef]
      exact sub_eq_zero.2 h6
    · intro hGy
      have hx1 : ‖(κ y).1‖ < δ / (k + 1) := by
        rw [hNdef] at hyN
        exact hyN.2
      obtain ⟨x, hxdef⟩ : ∃ x, x = (κ y).1 := ⟨_, rfl⟩
      rw [← hxdef] at hx1
      have hxk1 : ‖x‖ * (k + 1) < δ := (lt_div_iff₀ (by positivity)).1 hx1
      have hxδ : ‖x‖ < δ := by
        refine lt_of_le_of_lt ?_ hxk1
        exact le_mul_of_one_le_right (norm_nonneg _) (by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith)
      have hxr : ‖x‖ < r := (hδ' (by rwa [dist_zero_right])).1
      have h2x : (κ y).2 = h x := by
        rw [hGdef] at hGy
        rw [hxdef]
        exact sub_eq_zero.1 hGy
      obtain ⟨γ, hγ0, hder, hgr, hlim⟩ := part1 x hxr
      have hγ0' : γ 0 = κ y := by
        rw [hγ0]
        exact Prod.ext hxdef h2x.symm
      have hdec := en_decay (g := fun t => (γ t).1) (v := fun t => (W (γ t)).1) (T := 0) (c := c)
        (ρ := δ ^ 2) hc.le
        (fun t ht => (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt
          |>.comp_hasDerivWithinAt t (hder t ht))
        (fun t ht hen => by
          have hn : ‖(γ t).1‖ < δ := by
            have h1 : ‖(γ t).1‖ ^ 2 < δ ^ 2 := lt_of_le_of_lt (norm_sq_le_en _) hen
            exact lt_of_pow_lt_pow_left₀ 2 hδ.le h1
          have hz := hδ' (y := (γ t).1) (by rwa [dist_zero_right])
          have hzz : γ t = ((γ t).1, h (γ t).1) := Prod.ext rfl (hgr t ht).1
          have he : ‖(R (γ t)).1‖ ≤ c / (2 * (k + 1)) * ‖(γ t).1‖ := by
            refine le_trans (norm_fst_le _) ?_
            rw [hzz]
            exact hz.2.2.2
          have hW1 : (W (γ t)).1 = fun i => -(a i) * (γ t).1 i + (R (γ t)).1 i := by
            rw [hWR]
            rfl
          show ∑ i, (γ t).1 i * (W (γ t)).1 i ≤ -(c / 2) * en (γ t).1
          rw [hW1]
          exact quad_bound a (γ t).1 (R (γ t)).1 hc hca he)
        (by
          show en (γ 0).1 < δ ^ 2
          rw [hγ0]
          have h1 : en x ≤ k * ‖x‖ ^ 2 := by
            have h2 : ∀ i, x i ^ 2 ≤ ‖x‖ ^ 2 := fun i => by
              have h3 := norm_le_pi_norm x i
              rw [Real.norm_eq_abs] at h3
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h3 2
            refine le_trans (Finset.sum_le_sum fun i _ => h2 i) ?_
            simp
          have h4 : (k : ℝ) * ‖x‖ ^ 2 ≤ (‖x‖ * (k + 1)) ^ 2 := by
            have h5 : (k : ℝ) ≤ (k + 1) ^ 2 := by
              have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              nlinarith
            rw [mul_pow, mul_comm (‖x‖ ^ 2)]
            exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
          exact lt_of_le_of_lt (h1.trans h4)
            (pow_lt_pow_left₀ hxk1 (by positivity) two_ne_zero))
      have hγU : ∀ t, 0 ≤ t → γ t ∈ U := by
        intro t ht
        have hn : ‖(γ t).1‖ < δ := by
          have h1 : ‖(γ t).1‖ ^ 2 < δ ^ 2 := lt_of_le_of_lt (norm_sq_le_en _) (hdec t ht).1
          exact lt_of_pow_lt_pow_left₀ 2 hδ.le h1
        have hz := hδ' (y := (γ t).1) (by rwa [dist_zero_right])
        have hzz : γ t = ((γ t).1, h (γ t).1) := Prod.ext rfl (hgr t ht).1
        rw [hzz]
        exact hz.2.1
      obtain ⟨u, hudef⟩ : ∃ u : ℝ → X, u = fun t => φ (γ t) := ⟨_, rfl⟩
      have hu : IsIntegralCurveOn u V (Ioi 0) := by
        intro t ht
        have ht0 : (0 : ℝ) < t := ht
        have hγd : HasDerivAt γ (W (γ t)) t := (hder t ht0.le).hasDerivAt (Ici_mem_nhds ht0)
        have hmem := hγU t ht0.le
        have h1 : HasDerivAt (fun t => y0 + Lc (γ t)) (chartField V p (y0 + Lc (γ t))) t := by
          have h2 := ((Lc : Ph k m →L[ℝ] E).hasFDerivAt.comp_hasDerivAt t hγd).const_add y0
          have e : (Lc : Ph k m →L[ℝ] E) (W (γ t)) = chartField V p (y0 + Lc (γ t)) := by
            rw [hWdef]
            show Lc (Lc.symm (vc (y0 + Lc (γ t)))) = _
            rw [Lc.apply_symm_apply, hvcV _ (hUball _ hmem)]
          rw [e] at h2
          exact h2
        have h3 := hasMFDerivAt_chart V p (fun t => y0 + Lc (γ t)) t (hball (hUball _ hmem)) h1
        have e1 : ((extChartAt 𝓘(ℝ, E) p).symm ∘ fun t => y0 + Lc (γ t)) = u := by
          rw [hudef]
          funext s
          exact (hφv _).symm
        rw [e1] at h3
        have e2 : (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc (γ t)) = u t := congrFun e1 t
        have key : ∀ q q' : X, q = q' →
            ((1 : ℝ →L[ℝ] ℝ).smulRight (V q) : ℝ →L[ℝ] E) =
              (1 : ℝ →L[ℝ] ℝ).smulRight (V q') := by
          rintro q _ rfl
          rfl
        exact key _ _ e2 ▸ h3
      obtain ⟨w, hwdef⟩ : ∃ w : ℝ → X, w = fun t => F.act t (F.act (-1) (u 1)) := ⟨_, rfl⟩
      have hw : IsIntegralCurve w V := by
        rw [hwdef, hVdef]
        exact (gradientLine_iff M J f _).mp (F.solves _)
      have hw1 : u 1 = w 1 := by
        rw [hwdef]
        show u 1 = F.act 1 (F.act (-1) (u 1))
        rw [← F.compose, add_neg_cancel, F.initial]
      have huw : ∀ t, 0 < t → u t = w t := by
        intro t ht
        have hX1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
            (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) := hVs.of_le hd1
        exact isIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (a := 0) (b := t + 2)
          (t₀ := 1) ⟨one_pos, by linarith⟩ hX1 (hu.mono Ioo_subset_Ioi_self)
          (hw.isIntegralCurveOn _) hw1 ⟨ht, by linarith⟩
      have hφc : ∀ z ∈ U, ContinuousAt φ z := fun z hz =>
        (hφ.continuousOn).continuousAt (hUopen.mem_nhds hz)
      have hu0 : u 0 = w 0 := by
        have h1 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := by
          have h2 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) :=
            (hder 0 (left_mem_Ici)).continuousWithinAt.mono_left
              (nhdsWithin_mono _ Ioi_subset_Ici_self)
          rw [hudef]
          exact (hφc _ (hγU 0 le_rfl)).tendsto.comp h2
        have h3 : Tendsto u (𝓝[>] 0) (𝓝 (w 0)) := by
          have hwc : Continuous w := hwdef ▸ continuous_curve F _
          refine ((hwc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht using (huw t ht).symm
        exact tendsto_nhds_unique h1 h3
      have hyu : u 0 = y := by
        rw [hudef]
        show φ (γ 0) = y
        rw [hγ0', hφκ y hyO]
      have hyw : y = F.act (-1) (u 1) := by
        rw [← hyu, hu0, hwdef]
        exact F.initial _
      have hlimu : Tendsto u atTop (𝓝 p) := by
        have h1 := (hφc 0 hU0).tendsto.comp hlim
        rw [hφ0] at h1
        rw [hudef]
        exact h1
      refine Tendsto.congr' ?_ hlimu
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
      rw [huw t ht, hwdef, hyw]
  · intro y hyN w
    change Fin m → ℝ at w
    have hyO := hNO hyN
    have hz := hκU y hyO
    have hφd : MDifferentiableAt 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (κ y) :=
      (hφ.contMDiffAt (hUopen.mem_nhds hz)).mdifferentiableAt hd1
    have hGd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) G (φ (κ y)) := by
      rw [hφκ y hyO]
      exact (hGs.contMDiffAt (hOopen.mem_nhds hyO)).mdifferentiableAt hd1
    have hcomp := mfderiv_comp (κ y) hGd hφd
    have e : G ∘ φ =ᶠ[𝓝 (κ y)] fun u : Ph k m => u.2 - h u.1 := by
      filter_upwards [hUopen.mem_nhds hz] with v hv
      rw [hGdef]
      show (κ (φ v)).2 - h (κ (φ v)).1 = v.2 - h v.1
      rw [hκφ v hv]
    rw [e.mfderiv_eq, mfderiv_eq_fderiv] at hcomp
    have hfd : HasFDerivAt (fun u : Ph k m => u.2 - h u.1)
        (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ) -
          (fderiv ℝ h (κ y).1).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)))
        (κ y) :=
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt.sub
        ((((hh.differentiable hd1) (κ y).1).hasFDerivAt).comp (κ y)
          (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt)
    rw [hfd.fderiv] at hcomp
    have h1 := DFunLike.congr_fun hcomp ((0, w) : Ph k m)
    have h2 : w - fderiv ℝ h (κ y).1 0 = (show Fin m → ℝ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) G (φ (κ y))
          (mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (κ y) ((0, w) : Ph k m))) := h1
    rw [map_zero, sub_zero] at h2
    have h3 : ∃ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) G (φ (κ y)) v = w := ⟨_, h2.symm⟩
    rwa [hφκ y hyO] at h3

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice
end

import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Cross.Graph

/-!
# Cross-sectional disks in the unstable and stable manifolds

J. Weber, *The Morse–Witten complex via dynamical systems*, arXiv:math/0411465, §3.3.
The disk is a transversal slice of the global leaf chart of the stable set of `p` for the
ascending flow (the descending unstable manifold).  Embeddedness comes from the local stable graph
at `p`, transversality from the Morse–Smale condition.  The side of `q` is the same statement for
`-f` and the time reversed flow.
-/

noncomputable section
open scoped Manifold ContDiff Topology NNReal
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Cross

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.MC.StableManifold

attribute [local instance 2000] GradientFlowExistence.t2_normed

/-- The derivative of the flow with respect to the initial value solves the linearized equation. -/
theorem variation {n P : Type} [NormedAddCommGroup n] [NormedSpace ℝ n]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (Θ : ℝ × n → P) (V : Set (ℝ × n)) (hV : IsOpen V)
    (hΘ : ContDiffOn ℝ ∞ Θ V) (W : P → P) (hW : Differentiable ℝ W)
    (hode : ∀ q ∈ V, fderiv ℝ Θ q (1, 0) = W (Θ q)) (t : ℝ) (e : n) (h : (t, e) ∈ V) (u : n) :
    HasDerivAt (fun t => fderiv ℝ Θ (t, e) (0, u))
      (fderiv ℝ W (Θ (t, e)) (fderiv ℝ Θ (t, e) (0, u))) t := by
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hΘat : ∀ q ∈ V, ContDiffAt ℝ ∞ Θ q := fun q hq => hΘ.contDiffAt (hV.mem_nhds hq)
  have h1 : ∀ᶠ q in 𝓝 (t, e), HasFDerivAt Θ (fderiv ℝ Θ q) q :=
    Filter.Eventually.mono (hV.mem_nhds h) fun q hq =>
      ((hΘat q hq).differentiableAt hd1).hasFDerivAt
  have h2 : DifferentiableAt ℝ (fderiv ℝ Θ) (t, e) :=
    ((hΘat _ h).fderiv_right (m := ∞) (by exact_mod_cast le_refl _)).differentiableAt hd1
  have hsym := second_derivative_symmetric_of_eventually h1 h2.hasFDerivAt (1, 0) (0, u)
  have hline : HasDerivAt (fun s : ℝ => (s, e)) ((1 : ℝ), (0 : n)) t :=
    (hasDerivAt_id t).prod (hasDerivAt_const t e)
  have hB : HasDerivAt (fun s => fderiv ℝ Θ (s, e))
      (fderiv ℝ (fderiv ℝ Θ) (t, e) (1, 0)) t := by
    have h2' : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (t, e))
        ((fun s : ℝ => (s, e)) t) := h2.hasFDerivAt
    exact h2'.comp_hasDerivAt t hline
  have hC := hB.clm_apply (hasDerivAt_const t ((0 : ℝ), u))
  simp only [map_zero, add_zero] at hC
  refine hC.congr_deriv ?_
  rw [hsym]
  have h3 : HasFDerivAt (fun q => fderiv ℝ Θ q (1, 0))
      ((fderiv ℝ (fderiv ℝ Θ) (t, e)).flip (1, 0)) (t, e) := by
    have := h2.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : n)) (t, e))
    simpa using this
  have h4 : HasFDerivAt (fun q => W (Θ q))
      ((fderiv ℝ W (Θ (t, e))).comp (fderiv ℝ Θ (t, e))) (t, e) :=
    (hW _).hasFDerivAt.comp (t, e) ((hΘat _ h).differentiableAt hd1).hasFDerivAt
  have h5 : HasFDerivAt (fun q => fderiv ℝ Θ q (1, 0))
      ((fderiv ℝ W (Θ (t, e))).comp (fderiv ℝ Θ (t, e))) (t, e) :=
    h4.congr_of_eventuallyEq (Filter.Eventually.mono (hV.mem_nhds h) fun q hq => hode q hq)
  exact DFunLike.congr_fun (h3.unique h5) (0, u)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}

abbrev Pt (k m : ℕ) : Type := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)

theorem side (F : GradientFlow J f) (hMS : IsMorseSmale F) (k m : ℕ)
    (hkm : k + m = Module.finrank ℝ E) (A : Pt k m →L[ℝ] Pt k m) (g : Pt k m → Pt k m)
    (δ : ℝ) (φ : PartialHomeomorph (Pt k m) X) (hg1 : ContDiff ℝ 1 g) (K : ℝ≥0)
    (hLip : LipschitzWith K g) (hsrc : φ.source = Metric.ball 0 δ) (r : X)
    (hr : r ∈ criticalLocus E f) (hidx : morseIndex E f r = k) (hφ0 : φ 0 = r)
    (hφs : ContMDiffOn 𝓘(ℝ, Pt k m) 𝓘(ℝ, E) ∞ φ φ.source)
    (hφinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Pt k m) ∞ φ.symm φ.target)
    (hODE : ∀ (x : X) (T : ℝ), (∀ t ∈ Icc (0 : ℝ) T, F.act (-t) x ∈ φ.target) →
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => φ.symm (F.act (-s) x))
        (A (φ.symm (F.act (-t) x)) + g (φ.symm (F.act (-t) x))) (Icc 0 T) t)
    (p : X) (hp : p ∈ criticalLocus E f) (hpidx : morseIndex E f p = k + 1) (a0 : Pt k m)
    (ha0 : a0 ∈ Metric.ball (0 : Pt k m) δ) (hst : φ a0 ∈ stable F p)
    (hun : φ a0 ∈ unstable F r) (hback : ∀ t : ℝ, 0 ≤ t → F.act (-t) (φ a0) ∈ φ.target) :
    ∃ (σ : EuclideanSpace ℝ (Fin k) → Pt k m) (U : Set (EuclideanSpace ℝ (Fin k))),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin k)) ∈ U ∧ ContDiffOn ℝ 1 σ U ∧ σ 0 = a0 ∧
      (∀ a ∈ U, σ a ∈ Metric.ball (0 : Pt k m) δ ∧ φ (σ a) ∈ stable F p) ∧
      (∀ (v : EuclideanSpace ℝ (Fin k)) (w : ℝ → Pt k m),
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (A (w t)
          + fderiv ℝ g (φ.symm (F.act (-t) (φ a0))) (w t)) (Ici 0) t) →
        w 0 = fderiv ℝ σ 0 v → Tendsto w atTop (𝓝 0) → v = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 (φ a0), ∀ z ∈ W, z ∈ stable F p →
        ∃ s : ℝ, |s| ≤ ε ∧ ∃ a ∈ U, ‖a‖ ≤ ε ∧ z = F.act s (φ (σ a)) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hM : IsMorse E f := hMS.1
  have hf := hM.1
  have hT := (StableManifold.proved E X M f hM).2 J F
  have hleafp := (hT p hp).2.1
  have hleafr := (hT r hr).2.2.1
  rw [hpidx] at hleafp
  rw [hidx] at hleafr
  obtain ⟨ι, hιs, -, hιr, hιd⟩ := hleafp
  obtain ⟨ι', -, -, hιr', hιd'⟩ := hleafr
  obtain ⟨n1, n2, hn1, N, χ, h, hNo, hpN, hχs, hχd, hχinj, hh, hgraph⟩ := local_graph hM F p hp
  rw [hpidx] at hn1
  subst hn1
  have ha0s : a0 ∈ φ.source := by
    rw [hsrc]
    exact ha0
  obtain ⟨q0, hq0⟩ : φ a0 ∈ range ι := by
    rw [hιr]
    exact hst
  have hstab : ∀ q, ι q ∈ stable F p := fun q => hιr ▸ mem_range_self q
  have hflowst : ∀ (s : ℝ) (z : X), z ∈ stable F p → F.act s z ∈ stable F p := by
    intro s z hz
    have h1 : Tendsto (fun t : ℝ => F.act (t + s) z) atTop (𝓝 p) :=
      hz.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
    exact h1.congr fun t => F.compose t s z
  obtain ⟨T, hTN⟩ : ∃ T : ℝ, F.act T (φ a0) ∈ N := (hst.eventually (hNo.mem_nhds hpN)).exists
  have hFc : ∀ t, Continuous (F.act t) := fun t => (flow_contMDiff F t).continuous
  -- the leaf chart read in the local graph at `p`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin (k + 1) → ℝ) → Ph (k + 1) n2, Ψ = fun q => χ (F.act T (ι q)) :=
    ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Set (Fin (k + 1) → ℝ), O = (fun q => F.act T (ι q)) ⁻¹' N := ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hO]
    exact hNo.preimage ((hFc T).comp hιs.continuous)
  have hq0O : q0 ∈ O := by
    rw [hO]
    show F.act T (ι q0) ∈ N
    rw [hq0]
    exact hTN
  have hΨs : ContDiffOn ℝ ∞ Ψ O := by
    rw [hΨ]
    exact contMDiffOn_iff_contDiffOn.mp
      (hχs.comp ((flow_contMDiff F T).comp hιs).contMDiffOn fun q hq => by
        rw [hO] at hq
        exact hq)
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ q0) q0 :=
    ((hΨs.contDiffAt (hOo.mem_nhds hq0O)).differentiableAt hd1).hasFDerivAt
  obtain ⟨DΨ, hDΨ⟩ : ∃ DΨ : (Fin (k + 1) → ℝ) →L[ℝ] Ph (k + 1) n2, DΨ = fderiv ℝ Ψ q0 :=
    ⟨_, rfl⟩
  rw [← hDΨ] at hΨd
  obtain ⟨DΘ, hDΘ⟩ : ∃ DΘ : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ),
      DΘ = (ContinuousLinearMap.fst ℝ _ _).comp DΨ := ⟨_, rfl⟩
  have hΨgr : (fun q => ((Ψ q).1, h (Ψ q).1)) =ᶠ[𝓝 q0] Ψ := by
    filter_upwards [hOo.mem_nhds hq0O] with q hq
    rw [hO] at hq
    have h1 := hgraph _ hq (hflowst T _ (hstab q))
    rw [hΨ]
    exact Prod.ext rfl h1.symm
  have hΘd : HasFDerivAt (fun q => (Ψ q).1) DΘ q0 := by
    rw [hDΘ]
    exact (ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) (Fin n2 → ℝ)).hasFDerivAt.comp q0 hΨd
  have hDΨsplit : DΨ = DΘ.prod ((fderiv ℝ h (Ψ q0).1).comp DΘ) := by
    have h1 : HasFDerivAt (fun q => ((Ψ q).1, h (Ψ q).1))
        (DΘ.prod ((fderiv ℝ h (Ψ q0).1).comp DΘ)) q0 :=
      hΘd.prod ((hh (Ψ q0).1).hasFDerivAt.comp q0 hΘd)
    exact hΨd.unique (h1.congr_of_eventuallyEq hΨgr.symm)
  have hqN : F.act T (ι q0) ∈ N := by
    rw [hO] at hq0O
    exact hq0O
  have hDΨcomp : ∀ v, DΨ v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph (k + 1) n2) χ (F.act T (ι q0))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act T) (ι q0)
        (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ι q0 v)) := by
    have hι1 := ((hιs q0).mdifferentiableAt hd1).hasMFDerivAt
    have hF1 := (flow_mdifferentiableAt F T (ι q0)).hasMFDerivAt
    have hχ1 := ((hχs.contMDiffAt (hNo.mem_nhds hqN)).mdifferentiableAt hd1).hasMFDerivAt
    have h2 := HasMFDerivAt.comp q0 hχ1 (HasMFDerivAt.comp q0 hF1 hι1)
    have h3 : HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Ph (k + 1) n2) Ψ q0 DΨ :=
      hΨd.hasMFDerivAt
    have e : (χ ∘ F.act T ∘ ι) = Ψ := by
      rw [hΨ]
      rfl
    rw [e] at h2
    intro v
    exact DFunLike.congr_fun (hasMFDerivAt_unique h3 h2) v
  have hDΘinj : Function.Injective DΘ := by
    refine (injective_iff_map_eq_zero DΘ).mpr fun v hv => ?_
    have h1 : DΨ v = 0 := by
      rw [hDΨsplit]
      show (DΘ v, fderiv ℝ h (Ψ q0).1 (DΘ v)) = 0
      rw [hv, map_zero]
      rfl
    rw [hDΨcomp] at h1
    have h2 := hχd _ hqN (h1.trans (map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph (k + 1) n2) χ
      (F.act T (ι q0)))).symm)
    have h3 := flow_mfderiv_injective F T (ι q0) (h2.trans (map_zero
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act T) (ι q0))).symm)
    exact (hιd q0).1 (h3.trans (map_zero
      (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ι q0)).symm)
  -- the flow direction
  obtain ⟨Dι, hDι⟩ : ∃ Dι : (Fin (k + 1) → ℝ) →L[ℝ] E,
      ∀ v, Dι v = mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ι q0 v :=
    ⟨mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ι q0, fun _ => rfl⟩
  have hDιinj : Function.Injective Dι := fun a b hab => by
    rw [hDι, hDι] at hab
    exact (hιd q0).1 hab
  have hrangeTop : ∀ y : X, y = φ a0 → Set.range Dι = (decaying F atTop y : Set E) := by
    intro y hy
    have e : ι q0 = y := hq0.trans hy.symm
    subst e
    have h1 : Set.range Dι =
        Set.range (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ι q0).toLinearMap :=
      congrArg Set.range (funext hDι)
    exact h1.trans (hιd q0).2.2
  obtain ⟨V0z, hV0z⟩ : ∃ V0z : E, V0z = MC.gradient J f (φ a0) := ⟨_, rfl⟩
  have hdecTop : V0z ∈ (decaying F atTop (φ a0) : Set E) := by
    rw [hV0z]
    show Tendsto (fun t => metric J (F.act t (φ a0))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) (φ a0) (MC.gradient J f (φ a0)))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) (φ a0) (MC.gradient J f (φ a0)))) atTop (𝓝 0)
    refine (speed_tendsto (M := M) (J := J) hf p hp _ hst).congr fun t => ?_
    unfold speed
    rw [flow_mfderiv_gradient]
  have hunrev : Tendsto (fun t => F.act (-t) (φ a0)) atTop (𝓝 r) :=
    (tendsto_reverse (fun t => F.act t (φ a0)) (𝓝 r)).mpr hun
  have hdecBot : V0z ∈ (decaying F atBot (φ a0) : Set E) := by
    rw [hV0z]
    show Tendsto (fun t => metric J (F.act t (φ a0))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) (φ a0) (MC.gradient J f (φ a0)))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) (φ a0) (MC.gradient J f (φ a0)))) atBot (𝓝 0)
    refine (tendsto_reverse _ _).mp
      ((speed_tendsto (M := M) (J := J) hf r hr _ hunrev).congr fun t => ?_)
    unfold speed
    rw [flow_mfderiv_gradient]
  have hVne : V0z ≠ 0 := by
    intro h0
    rw [hV0z] at h0
    have hVs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
        (fun x => (⟨x, MC.gradient J f x⟩ : TangentBundle 𝓘(ℝ, E) X)) :=
      (contMDiff_gradient M J f hf).of_le hd1
    have hconst : IsIntegralCurve (fun _ : ℝ => φ a0) (MC.gradient J f) := by
      intro t
      have e : (1 : ℝ →L[ℝ] ℝ).smulRight (MC.gradient J f (φ a0)) = 0 := by
        rw [h0]
        exact ContinuousLinearMap.ext fun x => smul_zero _
      rw [e]
      exact hasMFDerivAt_const _ _
    have hflow : IsIntegralCurve (fun t => F.act t (φ a0)) (MC.gradient J f) :=
      fun t => flow_hasMFDerivAt F (φ a0) t
    have heq : (fun t => F.act t (φ a0)) = fun _ => φ a0 :=
      isIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hVs hflow hconst (F.initial _)
    have hp' : φ a0 = p := by
      have h1 : Tendsto (fun t => F.act t (φ a0)) atTop (𝓝 p) := hst
      rw [heq] at h1
      exact tendsto_nhds_unique tendsto_const_nhds h1
    have hr' : φ a0 = r := by
      have h1 : Tendsto (fun t => F.act t (φ a0)) atBot (𝓝 r) := hun
      rw [heq] at h1
      exact tendsto_nhds_unique tendsto_const_nhds h1
    rw [← hp', hr', hidx] at hpidx
    omega
  obtain ⟨v0, hv0⟩ : V0z ∈ Set.range Dι := by
    rw [hrangeTop _ rfl]
    exact hdecTop
  have hv0ne : v0 ≠ 0 := fun h0 => hVne (by rw [← hv0, h0, map_zero])
  -- a complement of the flow direction
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (Submodule.span ℝ {v0})
  have hW'r : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = Module.finrank ℝ W' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW'
    rw [finrank_span_singleton hv0ne, Module.finrank_fin_fun] at h1
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨e1⟩ : Nonempty (EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] W') :=
    ⟨LinearEquiv.ofFinrankEq _ _ hW'r⟩
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ),
      ∀ a, L a = (e1 a : Fin (k + 1) → ℝ) :=
    ⟨LinearMap.toContinuousLinearMap (W'.subtype.comp e1.toLinearMap), fun _ => rfl⟩
  have hLv : ∀ (a : EuclideanSpace ℝ (Fin k)) (c : ℝ), L a = c • v0 → a = 0 := by
    intro a c hac
    have h1 : L a ∈ Submodule.span ℝ {v0} ⊓ W' := by
      refine ⟨?_, ?_⟩
      · rw [hac]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v0)
      · rw [hL]
        exact (e1 a).2
    rw [hW'.inf_eq_bot, Submodule.mem_bot, hL, Submodule.coe_eq_zero] at h1
    exact e1.injective (h1.trans (map_zero e1).symm)
  -- the disk
  obtain ⟨U, hU⟩ : ∃ U : Set (EuclideanSpace ℝ (Fin k)),
      U = (fun a => ι (q0 + L a)) ⁻¹' φ.target := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : EuclideanSpace ℝ (Fin k) → Pt k m,
      σ = fun a => φ.symm (ι (q0 + L a)) := ⟨_, rfl⟩
  have haff : ContDiff ℝ ∞ fun a => q0 + L a := contDiff_const.add L.contDiff
  have hUo : IsOpen U := by
    rw [hU]
    exact φ.open_target.preimage (hιs.continuous.comp haff.continuous)
  have hUmem : ∀ a ∈ U, ι (q0 + L a) ∈ φ.target := fun a ha => by
    rw [hU] at ha
    exact ha
  have hU0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ U := by
    rw [hU]
    show ι (q0 + L 0) ∈ φ.target
    rw [map_zero, add_zero, hq0]
    exact φ.map_source ha0s
  have hσ0 : σ 0 = a0 := by
    rw [hσ]
    show φ.symm (ι (q0 + L 0)) = a0
    rw [map_zero, add_zero, hq0, φ.left_inv ha0s]
  have hσs : ContDiffOn ℝ ∞ σ U := by
    rw [hσ]
    exact contMDiffOn_iff_contDiffOn.mp
      (hφinv.comp (hιs.comp haff.contMDiff).contMDiffOn hUmem)
  have hφσ : ∀ a ∈ U, φ (σ a) = ι (q0 + L a) := fun a ha => by
    rw [hσ]
    exact φ.right_inv (hUmem a ha)
  refine ⟨σ, U, hUo, hU0, hσs.of_le hd1, hσ0, fun a ha => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hsrc, hσ]
    exact φ.map_target (hUmem a ha)
  · rw [hφσ a ha]
    exact hstab _
  · -- transversality
    intro v w hw hw0 hwt
    obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ × Pt k m → Pt k m, Θ = fun q => φ.symm (F.act (-q.1) (φ q.2)) :=
      ⟨_, rfl⟩
    obtain ⟨V, hVdef⟩ : ∃ V : Set (ℝ × Pt k m),
        V = {q | q.2 ∈ φ.source ∧ F.act (-q.1) (φ q.2) ∈ φ.target} := ⟨_, rfl⟩
    have hjoint : ContMDiffOn 𝓘(ℝ, ℝ × Pt k m) 𝓘(ℝ, E) ∞
        (fun q : ℝ × Pt k m => F.act (-q.1) (φ q.2)) {q | q.2 ∈ φ.source} := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ × Pt k m) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun q : ℝ × Pt k m => (-q.1, φ q.2)) {q | q.2 ∈ φ.source} := by
        refine ContMDiffOn.prod_mk (contDiff_fst.neg.contMDiff.contMDiffOn) ?_
        exact hφs.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq
      exact F.smooth.comp_contMDiffOn h1
    have hVo : IsOpen V := by
      rw [hVdef]
      exact hjoint.continuousOn.isOpen_inter_preimage
        (φ.open_source.preimage continuous_snd) φ.open_target
    have hΘs : ContDiffOn ℝ ∞ Θ V := by
      rw [hΘ, hVdef]
      exact contMDiffOn_iff_contDiffOn.mp
        (hφinv.comp (hjoint.mono fun q hq => hq.1) fun q hq => hq.2)
    have hVmem : ∀ t : ℝ, 0 ≤ t → (t, a0) ∈ V := fun t ht => by
      rw [hVdef]
      exact ⟨ha0s, hback t ht⟩
    have hΘ0 : ∀ a ∈ φ.source, Θ (0, a) = a := fun a ha => by
      rw [hΘ]
      show φ.symm (F.act (-0) (φ a)) = a
      rw [neg_zero, F.initial, φ.left_inv ha]
    have hΘdiff : ∀ q ∈ V, HasFDerivAt Θ (fderiv ℝ Θ q) q := fun q hq =>
      ((hΘs.contDiffAt (hVo.mem_nhds hq)).differentiableAt hd1).hasFDerivAt
    obtain ⟨G, hG⟩ : ∃ G : Pt k m → Pt k m, G = fun y => A y + g y := ⟨_, rfl⟩
    have hgd : Differentiable ℝ g := hg1.differentiable le_rfl
    have hGd : ∀ y, HasFDerivAt G (A + fderiv ℝ g y) y := fun y => by
      rw [hG]
      exact A.hasFDerivAt.add (hgd y).hasFDerivAt
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → Pt k m, Z = fun t => fderiv ℝ Θ (t, a0) (0, w 0) := ⟨_, rfl⟩
    have hZpos : ∀ t0 : ℝ, 0 < t0 →
        HasDerivAt Z (A (Z t0) + fderiv ℝ g (Θ (t0, a0)) (Z t0)) t0 := by
      intro t0 ht0
      have hsub : Icc (0 : ℝ) (t0 + 1) ×ˢ ({a0} : Set (Pt k m)) ⊆ V := by
        rintro ⟨t, a⟩ ⟨ht, ha⟩
        rw [mem_singleton_iff] at ha
        change a = a0 at ha
        rw [ha]
        exact hVmem t ht.1
      obtain ⟨u1, v1, -, hv1, hu1, hv1a, huv⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton hVo hsub
      have hV1o : IsOpen (Ioo (0 : ℝ) (t0 + 1) ×ˢ v1) := isOpen_Ioo.prod hv1
      have hV1V : Ioo (0 : ℝ) (t0 + 1) ×ˢ v1 ⊆ V := fun q hq =>
        huv ⟨hu1 (Ioo_subset_Icc_self hq.1), hq.2⟩
      have hode : ∀ q ∈ Ioo (0 : ℝ) (t0 + 1) ×ˢ v1, fderiv ℝ Θ q (1, 0) = G (Θ q) := by
        rintro ⟨t, a⟩ ⟨ht, ha⟩
        have hmem : ∀ s ∈ Icc (0 : ℝ) (t0 + 1), F.act (-s) (φ a) ∈ φ.target := fun s hs => by
          have h1 := huv (show (s, a) ∈ u1 ×ˢ v1 from ⟨hu1 hs, ha⟩)
          rw [hVdef] at h1
          exact h1.2
        have h1 := (hODE (φ a) (t0 + 1) hmem t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)
        have h2 : HasDerivAt (fun s => Θ (s, a)) (fderiv ℝ Θ (t, a) (1, 0)) t :=
          (hΘdiff _ (hV1V ⟨ht, ha⟩)).comp_hasDerivAt t
            ((hasDerivAt_id t).prod (hasDerivAt_const t a))
        have e : (fun s => Θ (s, a)) = fun s => φ.symm (F.act (-s) (φ a)) := by
          rw [hΘ]
        rw [e] at h2
        rw [h2.unique h1, hG, hΘ]
      have h1 := variation Θ _ hV1o (hΘs.mono hV1V) G (fun y => (hGd y).differentiableAt) hode
        t0 a0 ⟨⟨ht0, by linarith⟩, hv1a rfl⟩ (w 0)
      rw [(hGd _).fderiv] at h1
      rw [hZ]
      exact h1
    have hZ0 : Z 0 = w 0 := by
      have h1 : HasFDerivAt (fun a => Θ (0, a))
          ((fderiv ℝ Θ (0, a0)).comp (ContinuousLinearMap.inr ℝ ℝ (Pt k m))) a0 :=
        (hΘdiff _ (hVmem 0 le_rfl)).comp a0 ((hasFDerivAt_const (0 : ℝ) a0).prod (hasFDerivAt_id a0))
      have h2 : HasFDerivAt (fun a => Θ (0, a)) (ContinuousLinearMap.id ℝ (Pt k m)) a0 := by
        refine (hasFDerivAt_id a0).congr_of_eventuallyEq ?_
        filter_upwards [φ.open_source.mem_nhds ha0s] with a ha using hΘ0 a ha
      rw [hZ]
      exact DFunLike.congr_fun (h1.unique h2) (w 0)
    obtain ⟨I, hI⟩ : ∃ I : Set ℝ, I = (fun t : ℝ => (t, a0)) ⁻¹' V := ⟨_, rfl⟩
    have hIo : IsOpen I := by
      rw [hI]
      exact hVo.preimage (continuous_id.prod_mk continuous_const)
    have h0I : (0 : ℝ) ∈ I := by
      rw [hI]
      exact hVmem 0 le_rfl
    have hZs : ContDiffOn ℝ ∞ Z I := by
      have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Θ) V :=
        hΘs.fderiv_of_isOpen hVo (by exact_mod_cast le_refl _)
      have h2 : ContDiffOn ℝ ∞ (fun t : ℝ => fderiv ℝ Θ (t, a0)) I :=
        h1.comp (contDiff_id.prod contDiff_const).contDiffOn fun t ht => by
          rw [hI] at ht
          exact ht
      rw [hZ]
      exact h2.clm_apply contDiffOn_const
    have huc : ContinuousAt (fun t => Θ (t, a0)) 0 :=
      (hΘs.continuousOn.continuousAt (hVo.mem_nhds (hVmem 0 le_rfl))).comp
        (f := fun t : ℝ => (t, a0)) (continuous_id.prod_mk continuous_const).continuousAt
    have hDg : Continuous (fderiv ℝ g) := hg1.continuous_fderiv le_rfl
    have hZd : ∀ t : ℝ, 0 ≤ t → HasDerivAt Z (A (Z t) + fderiv ℝ g (Θ (t, a0)) (Z t)) t := by
      intro t ht
      rcases ht.lt_or_eq with ht' | rfl
      · exact hZpos t ht'
      have h1 : HasDerivAt Z (deriv Z 0) 0 :=
        ((hZs.contDiffAt (hIo.mem_nhds h0I)).differentiableAt hd1).hasDerivAt
      have h2 : ContinuousAt (deriv Z) 0 :=
        (hZs.continuousOn_deriv_of_isOpen hIo hd1).continuousAt (hIo.mem_nhds h0I)
      have h3 : ContinuousAt (fun t => A (Z t) + fderiv ℝ g (Θ (t, a0)) (Z t)) 0 := by
        have hZc : ContinuousAt Z 0 := h1.continuousAt
        refine (A.continuous.continuousAt.comp hZc).add ?_
        exact isBoundedBilinearMap_apply.continuous.continuousAt.comp
          (f := fun t => (fderiv ℝ g (Θ (t, a0)), Z t))
          ((hDg.continuousAt.comp (f := fun t => Θ (t, a0)) huc).prod hZc)
      have h4 : deriv Z 0 = A (Z 0) + fderiv ℝ g (Θ (0, a0)) (Z 0) := by
        refine tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ)) (h2.tendsto.mono_left nhdsWithin_le_nhds)
          ((h3.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact ((hZpos t ht).deriv).symm
      exact h1.congr_deriv h4
    have hΘu : ∀ t, Θ (t, a0) = φ.symm (F.act (-t) (φ a0)) := fun t => by rw [hΘ]
    have hZw : ∀ t : ℝ, 0 ≤ t → Z t = w t := by
      intro t ht
      have hlip : ∀ s : ℝ, LipschitzWith (‖A‖₊ + K)
          (fun x => A x + fderiv ℝ g (Θ (s, a0)) x) := by
        intro s
        have h1 : ‖fderiv ℝ g (Θ (s, a0))‖₊ ≤ K := norm_fderiv_le_of_lipschitz ℝ hLip
        exact A.lipschitz.add ((fderiv ℝ g (Θ (s, a0))).lipschitz.weaken h1)
      refine ODE_solution_unique (v := fun s x => A x + fderiv ℝ g (Θ (s, a0)) x) (a := 0) (b := t)
        hlip (fun s hs => (hZd s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => (hZd s hs.1).hasDerivWithinAt)
        (fun s hs => (hw s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
        (fun s hs => ?_) hZ0 ⟨ht, le_rfl⟩
      have h1 := (hw s hs.1).mono (Ici_subset_Ici.mpr hs.1)
      rw [← hΘu] at h1
      exact h1
    have hZt : Tendsto Z atTop (𝓝 0) := by
      refine hwt.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht using (hZw t ht).symm
    -- the vector `dφ (w 0)`
    obtain ⟨Dφ, hDφ⟩ : ∃ Dφ : Pt k m →L[ℝ] E,
        ∀ y, y = a0 → HasMFDerivAt 𝓘(ℝ, Pt k m) 𝓘(ℝ, E) φ y Dφ := by
      refine ⟨mfderiv 𝓘(ℝ, Pt k m) 𝓘(ℝ, E) φ a0, fun y hy => ?_⟩
      subst hy
      exact ((hφs.contMDiffAt (φ.open_source.mem_nhds ha0s)).mdifferentiableAt hd1).hasMFDerivAt
    have hξ : Dφ (w 0) = Dι (L v) := by
      have hσd : HasFDerivAt σ (fderiv ℝ σ 0) 0 :=
        ((hσs.contDiffAt (hUo.mem_nhds hU0)).differentiableAt hd1).hasFDerivAt
      have h1 := HasMFDerivAt.comp 0 (hDφ (σ 0) hσ0) hσd.hasMFDerivAt
      have hιq : ∀ q, q = q0 → HasMFDerivAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ι q Dι := by
        intro q hq
        subst hq
        have e : Dι = mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ι q :=
          ContinuousLinearMap.ext hDι
        rw [e]
        exact ((hιs q).mdifferentiableAt hd1).hasMFDerivAt
      have hA : HasFDerivAt (fun a => q0 + L a) L 0 := L.hasFDerivAt.const_add q0
      have h2 := HasMFDerivAt.comp 0 (hιq (q0 + L 0) (by rw [map_zero, add_zero])) hA.hasMFDerivAt
      have h3 : (ι ∘ fun a => q0 + L a) =ᶠ[𝓝 0] (φ ∘ σ) := by
        filter_upwards [hUo.mem_nhds hU0] with a ha using (hφσ a ha).symm
      have h4 := hasMFDerivAt_unique h2 (h1.congr_of_eventuallyEq h3)
      rw [hw0]
      exact (DFunLike.congr_fun h4 v).symm
    have hξbot : Dφ (w 0) ∈ (decaying F atBot (φ a0) : Set E) := by
      show Tendsto (fun t => metric J (F.act t (φ a0))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) (φ a0) (Dφ (w 0)))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) (φ a0) (Dφ (w 0)))) atBot (𝓝 0)
      refine (tendsto_reverse _ _).mp ?_
      obtain ⟨u, hu⟩ : ∃ u : ℝ → Pt k m, u = fun t => φ.symm (F.act (-t) (φ a0)) := ⟨_, rfl⟩
      have h0s : (0 : Pt k m) ∈ φ.source := by
        rw [hsrc]
        exact Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp ha0))
      have hrt : r ∈ φ.target := hφ0 ▸ φ.map_source h0s
      have hu0 : Tendsto u atTop (𝓝 0) := by
        have h1 := (φ.continuousAt_symm hrt).tendsto.comp hunrev
        have e : φ.symm r = 0 := by rw [← hφ0, φ.left_inv h0s]
        rw [e] at h1
        rw [hu]
        exact h1
      obtain ⟨N0, hN0⟩ : ∃ N0 : Set (Pt k m), N0 = φ.source ∩ φ ⁻¹' (chartAt E r).source :=
        ⟨_, rfl⟩
      have hN0o : IsOpen N0 := by
        rw [hN0]
        exact hφs.continuousOn.isOpen_inter_preimage φ.open_source (chartAt E r).open_source
      have h0N0 : (0 : Pt k m) ∈ N0 := by
        rw [hN0]
        refine ⟨h0s, ?_⟩
        show φ 0 ∈ (chartAt E r).source
        rw [hφ0]
        exact mem_chart_source E r
      obtain ⟨c, hc⟩ : ∃ c : Pt k m → E, c = fun y => extChartAt 𝓘(ℝ, E) r (φ y) := ⟨_, rfl⟩
      have hcs : ContDiffOn ℝ ∞ c N0 := by
        rw [hc]
        refine contMDiffOn_iff_contDiffOn.mp ?_
        refine (contMDiffOn_extChartAt (n := ∞) (x := r)).comp (hφs.mono ?_) ?_
        · rw [hN0]
          exact inter_subset_left
        · intro y hy
          rw [hN0] at hy
          exact hy.2
      have hcd : ∀ y ∈ N0, HasFDerivAt c (fderiv ℝ c y) y := fun y hy =>
        ((hcs.contDiffAt (hN0o.mem_nhds hy)).differentiableAt hd1).hasFDerivAt
      have hDc : ContinuousAt (fderiv ℝ c) 0 :=
        (hcs.continuousOn_fderiv_of_isOpen hN0o hd1).continuousAt (hN0o.mem_nhds h0N0)
      have hc0 : c 0 = extChartAt 𝓘(ℝ, E) r r := by rw [hc, ← hφ0]
      have hcu : Tendsto (fun t => c (u t)) atTop (𝓝 (extChartAt 𝓘(ℝ, E) r r)) := by
        rw [← hc0]
        exact (hcs.continuousOn.continuousAt (hN0o.mem_nhds h0N0)).tendsto.comp hu0
      have hDcZ : Tendsto (fun t => fderiv ℝ c (u t) (Z t)) atTop (𝓝 0) := by
        have h1 := (isBoundedBilinearMap_apply.continuous.tendsto
          (fderiv ℝ c 0, (0 : Pt k m))).comp ((hDc.tendsto.comp hu0).prod_mk_nhds hZt)
        have e : (fderiv ℝ c 0) (0 : Pt k m) = 0 := map_zero _
        rw [e] at h1
        exact h1
      refine Tendsto.congr' ?_ (chart_metric_tendsto (M := M) (J := J) r _ _ hcu hDcZ)
      filter_upwards [eventually_ge_atTop 0, hu0.eventually (hN0o.mem_nhds h0N0)] with t ht htN
      have htN' := htN
      rw [hN0] at htN'
      have hut : u t = Θ (t, a0) := by rw [hu, hΘu]
      have hφu : φ (u t) = F.act (-t) (φ a0) := by
        rw [hu]
        exact φ.right_inv (hback t ht)
      -- derivative of the flow through the chart
      have hdφ : HasMFDerivAt 𝓘(ℝ, Pt k m) 𝓘(ℝ, E) φ (u t)
          ((psi r (c (u t))).comp (fderiv ℝ c (u t))) := by
        have hct : c (u t) ∈ (extChartAt 𝓘(ℝ, E) r).target := by
          rw [hc]
          refine (extChartAt 𝓘(ℝ, E) r).map_source ?_
          rw [extChartAt_source]
          exact htN'.2
        have h1 := (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) r).contMDiffAt
            ((isOpen_extChartAt_target r).mem_nhds hct)).mdifferentiableAt hd1).hasMFDerivAt
        have h2 := HasMFDerivAt.comp (u t) h1 (hcd _ htN).hasMFDerivAt
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [hN0o.mem_nhds htN] with y hy
        rw [hN0] at hy
        rw [hc]
        refine ((extChartAt 𝓘(ℝ, E) r).left_inv ?_).symm
        rw [extChartAt_source]
        exact hy.2
      have hdF : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act (-t)) (φ a0) (Dφ (w 0)) =
          psi r (c (u t)) (fderiv ℝ c (u t) (Z t)) := by
        have h1 := HasMFDerivAt.comp a0 (flow_mdifferentiableAt F (-t) (φ a0)).hasMFDerivAt
          (hDφ a0 rfl)
        have hΘt : HasFDerivAt (fun a => Θ (t, a))
            ((fderiv ℝ Θ (t, a0)).comp (ContinuousLinearMap.inr ℝ ℝ (Pt k m))) a0 :=
          (hΘdiff _ (hVmem t ht)).comp a0
            ((hasFDerivAt_const t a0).prod (hasFDerivAt_id a0))
        have hdφ' : ∀ y, y = u t → HasMFDerivAt 𝓘(ℝ, Pt k m) 𝓘(ℝ, E) φ y
            ((psi r (c (u t))).comp (fderiv ℝ c (u t))) := by
          intro y hy
          subst hy
          exact hdφ
        have h2 := HasMFDerivAt.comp a0 (hdφ' (Θ (t, a0)) hut.symm) hΘt.hasMFDerivAt
        have h3 : (F.act (-t) ∘ φ) =ᶠ[𝓝 a0] (φ ∘ fun a => Θ (t, a)) := by
          have h4 : ∀ᶠ a in 𝓝 a0, (t, a) ∈ V :=
            (continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds
              (hVo.mem_nhds (hVmem t ht))
          filter_upwards [h4] with a ha
          rw [hVdef] at ha
          show F.act (-t) (φ a) = φ (Θ (t, a))
          rw [hΘ]
          exact (φ.right_inv ha.2).symm
        have h5 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h3)
        have h6 := DFunLike.congr_fun h5 (w 0)
        rw [hZ]
        exact h6
      have key : ∀ (z z' : X) (x x' : E), z = z' → x = x' → metric J z x x = metric J z' x' x' := by
        rintro z _ x _ rfl rfl
        rfl
      refine key _ _ _ _ ?_ hdF.symm
      have h1 : (extChartAt 𝓘(ℝ, E) r).symm (c (u t)) = φ (u t) := by
        rw [hc]
        refine (extChartAt 𝓘(ℝ, E) r).left_inv ?_
        rw [extChartAt_source]
        exact htN'.2
      exact h1.trans hφu
    -- transversality of the two leaves
    haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (φ a0)) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    have hsup : leafTangent F atBot (φ a0) ⊔ leafTangent F atTop (φ a0) = ⊤ :=
      hMS.2 r hr p hp (φ a0) ⟨hun, hst⟩
    have hrankTop : Module.finrank ℝ (leafTangent F atTop (φ a0)) = k + 1 := by
      have key : ∀ y, y = φ a0 → Module.finrank ℝ (leafTangent F atTop y) = k + 1 := by
        intro y hy
        have e : ι q0 = y := hq0.trans hy.symm
        subst e
        rw [← (hιd q0).2.1]
        exact (LinearMap.finrank_range_of_inj (hιd q0).1).trans (Module.finrank_fin_fun ℝ)
      exact key _ rfl
    have hrankBot : Module.finrank ℝ (leafTangent F atBot (φ a0)) = m := by
      obtain ⟨b0, hb0⟩ : φ a0 ∈ range ι' := by
        rw [hιr']
        exact hun
      have key : ∀ y, y = φ a0 → Module.finrank ℝ (leafTangent F atBot y) = m := by
        intro y hy
        have e : ι' b0 = y := hb0.trans hy.symm
        subst e
        rw [← (hιd' b0).2.1]
        refine (LinearMap.finrank_range_of_inj (hιd' b0).1).trans
          ((Module.finrank_fin_fun ℝ).trans ?_)
        omega
      exact key _ rfl
    have hinf : Module.finrank ℝ
        (leafTangent F atBot (φ a0) ⊓ leafTangent F atTop (φ a0) : Submodule ℝ _) = 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (leafTangent F atBot (φ a0))
        (leafTangent F atTop (φ a0))
      rw [hsup, finrank_top, hrankBot, hrankTop] at h1
      have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (φ a0)) = Module.finrank ℝ E := rfl
      omega
    have hspan : Submodule.span ℝ {(show TangentSpace 𝓘(ℝ, E) (φ a0) from V0z)} =
        leafTangent F atBot (φ a0) ⊓ leafTangent F atTop (φ a0) := by
      refine Submodule.eq_of_le_of_finrank_le ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨Submodule.subset_span hdecBot, Submodule.subset_span hdecTop⟩
      · rw [hinf]
        exact (finrank_span_singleton (K := ℝ)
          (show (show TangentSpace 𝓘(ℝ, E) (φ a0) from V0z) ≠ 0 from hVne)).ge
    have hξmem : (show TangentSpace 𝓘(ℝ, E) (φ a0) from Dφ (w 0)) ∈
        leafTangent F atBot (φ a0) ⊓ leafTangent F atTop (φ a0) := by
      refine ⟨Submodule.subset_span hξbot, Submodule.subset_span ?_⟩
      have h1 : Dφ (w 0) ∈ Set.range Dι := ⟨L v, hξ.symm⟩
      rw [hrangeTop _ rfl] at h1
      exact h1
    rw [← hspan, Submodule.mem_span_singleton] at hξmem
    obtain ⟨c, hc⟩ := hξmem
    change c • V0z = Dφ (w 0) at hc
    rw [hξ, ← hv0, ← map_smul] at hc
    exact hLv v c (hDιinj hc).symm
  · -- local completeness
    intro ε hε
    obtain ⟨Ξf, hΞf⟩ : ∃ Ξf : ℝ × EuclideanSpace ℝ (Fin k) → Ph (k + 1) n2,
        Ξf = fun c => χ (F.act T (F.act c.1 (ι (q0 + L c.2)))) := ⟨_, rfl⟩
    have hjoint : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞
        (fun c : ℝ × EuclideanSpace ℝ (Fin k) => F.act T (F.act c.1 (ι (q0 + L c.2)))) := by
      have h1 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun c : ℝ × EuclideanSpace ℝ (Fin k) => (c.1, ι (q0 + L c.2))) :=
        contDiff_fst.contMDiff.prod_mk (hιs.comp (haff.comp contDiff_snd).contMDiff)
      exact (flow_contMDiff F T).comp (F.smooth.comp h1)
    obtain ⟨O2, hO2⟩ : ∃ O2 : Set (ℝ × EuclideanSpace ℝ (Fin k)),
        O2 = (fun c => F.act T (F.act c.1 (ι (q0 + L c.2)))) ⁻¹' N := ⟨_, rfl⟩
    have hO2o : IsOpen O2 := by
      rw [hO2]
      exact hNo.preimage hjoint.continuous
    have h0O2 : (0 : ℝ × EuclideanSpace ℝ (Fin k)) ∈ O2 := by
      rw [hO2]
      show F.act T (F.act 0 (ι (q0 + L 0))) ∈ N
      rw [F.initial, map_zero, add_zero, hq0]
      exact hTN
    have hΞs : ContDiffOn ℝ ∞ Ξf O2 := by
      rw [hΞf]
      exact contMDiffOn_iff_contDiffOn.mp (hχs.comp hjoint.contMDiffOn fun c hc => by
        rw [hO2] at hc
        exact hc)
    obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ℝ × EuclideanSpace ℝ (Fin k) → (Fin (k + 1) → ℝ),
        Ξ = fun c => (Ξf c).1 := ⟨_, rfl⟩
    have hΞs' : ContDiffAt ℝ ∞ Ξ 0 := by
      rw [hΞ]
      exact (hΞs.contDiffAt (hO2o.mem_nhds h0O2)).fst
    obtain ⟨DΞ, hDΞ⟩ : ∃ DΞ : (ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] (Fin (k + 1) → ℝ),
        DΞ = fderiv ℝ Ξ 0 := ⟨_, rfl⟩
    have hΞd : HasFDerivAt Ξ DΞ 0 := by
      rw [hDΞ]
      exact (hΞs'.differentiableAt hd1).hasFDerivAt
    have hDa : ∀ a, DΞ (0, a) = DΘ (L a) := by
      intro a
      have h1 : HasFDerivAt (fun a => Ξ (0, a))
          (DΞ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin k)))) 0 :=
        hΞd.comp (0 : EuclideanSpace ℝ (Fin k)) (f := fun a => ((0 : ℝ), a))
          ((hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin k))).prod (hasFDerivAt_id 0))
      have h2 : HasFDerivAt (fun a => (Ψ (q0 + L a)).1) (DΘ.comp L) 0 := by
        have h3 : HasFDerivAt (fun q => (Ψ q).1) DΘ (q0 + L 0) := by
          rw [map_zero, add_zero]
          exact hΘd
        exact h3.comp (0 : EuclideanSpace ℝ (Fin k)) (L.hasFDerivAt.const_add q0)
      have e : (fun a => Ξ (0, a)) = fun a => (Ψ (q0 + L a)).1 := by
        funext a
        rw [hΞ, hΞf, hΨ]
        show (χ (F.act T (F.act 0 (ι (q0 + L a))))).1 = (χ (F.act T (ι (q0 + L a)))).1
        rw [F.initial]
      rw [e] at h1
      exact DFunLike.congr_fun (h1.unique h2) a
    have hDs : DΞ (1, 0) = DΘ v0 := by
      have h1 : HasDerivAt (fun s => Ξ (s, 0)) (DΞ (1, 0)) 0 :=
        hΞd.comp_hasDerivAt (0 : ℝ) (f := fun s => (s, (0 : EuclideanSpace ℝ (Fin k))))
          ((hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin k))))
      have hχ1 : ∀ y, y = F.act T (ι q0) → HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Ph (k + 1) n2) χ y
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph (k + 1) n2) χ (F.act T (ι q0))) := by
        intro y hy
        subst hy
        exact ((hχs.contMDiffAt (hNo.mem_nhds hqN)).mdifferentiableAt hd1).hasMFDerivAt
      have h2 := HasMFDerivAt.comp (0 : ℝ) (hχ1 (F.act 0 (F.act T (ι q0))) (F.initial _))
        (flow_hasMFDerivAt F (F.act T (ι q0)) 0)
      have h3 := (hasMFDerivAt_iff_hasFDerivAt.mp h2).hasDerivAt
      have h4 := (ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) (Fin n2 → ℝ)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h3
      have e : (fun s => Ξ (s, 0)) =
          (ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) (Fin n2 → ℝ)) ∘
            (χ ∘ fun t => F.act t (F.act T (ι q0))) := by
        funext s
        rw [hΞ, hΞf]
        have e2 : F.act T (F.act s (ι (q0 + L 0))) = F.act s (F.act T (ι q0)) := by
          rw [map_zero, add_zero, ← F.compose, ← F.compose, add_comm]
        exact congrArg (fun z => (χ z).1) e2
      rw [e] at h1
      refine (h1.unique h4).trans ?_
      rw [hDΘ]
      show _ = (DΨ v0).1
      rw [hDΨcomp]
      have hV : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act T) (ι q0)
          (mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ι q0 v0) =
          MC.gradient J f (F.act 0 (F.act T (ι q0))) := by
        have h5 : mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, E) ι q0 v0 = MC.gradient J f (ι q0) := by
          rw [← hDι, hv0, hV0z, hq0]
        rw [h5, flow_mfderiv_gradient, F.initial]
      rw [hV]
      show (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Ph (k + 1) n2) χ (F.act T (ι q0))
        ((1 : ℝ) • (show E from MC.gradient J f (F.act 0 (F.act T (ι q0)))))).1 = _
      rw [one_smul]
    have hDsum : ∀ c : ℝ × EuclideanSpace ℝ (Fin k), DΞ c = DΘ (c.1 • v0 + L c.2) := by
      rintro ⟨s, a⟩
      have e : ((s, a) : ℝ × EuclideanSpace ℝ (Fin k)) = s • (1, 0) + (0, a) := by
        refine Prod.ext ?_ ?_
        · simp
        · simp
      rw [e, map_add, map_smul, hDs, hDa]
      simp
    have hDinj : Function.Injective DΞ := by
      refine (injective_iff_map_eq_zero DΞ).mpr fun c hc => ?_
      rw [hDsum] at hc
      have h1 : c.1 • v0 + L c.2 = 0 := hDΘinj (hc.trans (map_zero DΘ).symm)
      have h2 : c.2 = 0 := by
        refine hLv c.2 (-c.1) ?_
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right h1
      rw [h2, map_zero, add_zero] at h1
      have h3 : c.1 = 0 := (smul_eq_zero.mp h1).resolve_right hv0ne
      exact Prod.ext h3 h2
    have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin k)) =
        Module.finrank ℝ (Fin (k + 1) → ℝ) := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
        Module.finrank_fin_fun, add_comm]
    obtain ⟨e, he⟩ : ∃ e : (ℝ × EuclideanSpace ℝ (Fin k)) ≃L[ℝ] (Fin (k + 1) → ℝ),
        (e : (ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] (Fin (k + 1) → ℝ)) = DΞ := by
      refine ⟨(LinearMap.linearEquivOfInjective DΞ.toLinearMap hDinj hdim).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun c => rfl⟩
    have hstrict : HasStrictFDerivAt Ξ
        (e : (ℝ × EuclideanSpace ℝ (Fin k)) →L[ℝ] (Fin (k + 1) → ℝ)) 0 := by
      rw [he]
      exact hΞs'.hasStrictFDerivAt' hΞd hd1
    have hmap := hstrict.map_nhds_eq_of_equiv
    obtain ⟨B, hB⟩ : ∃ B : Set (ℝ × EuclideanSpace ℝ (Fin k)),
        B = {c | |c.1| ≤ ε ∧ ‖c.2‖ ≤ ε ∧ c.2 ∈ U ∧ c ∈ O2} := ⟨_, rfl⟩
    have hB0 : B ∈ 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin k)) := by
      have h1 : ∀ᶠ c in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin k)), |c.1| ≤ ε := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × EuclideanSpace ℝ (Fin k)) hε]
          with c hc
        rw [mem_closedBall_zero_iff, Prod.norm_def] at hc
        exact (le_max_left _ _).trans hc
      have h3 : ∀ᶠ c in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin k)), ‖c.2‖ ≤ ε := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × EuclideanSpace ℝ (Fin k)) hε]
          with c hc
        rw [mem_closedBall_zero_iff, Prod.norm_def] at hc
        exact (le_max_right _ _).trans hc
      have h4 : ∀ᶠ c in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin k)), c.2 ∈ U :=
        continuous_snd.continuousAt.preimage_mem_nhds (hUo.mem_nhds hU0)
      have h5 : ∀ᶠ c in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin k)), c ∈ O2 := hO2o.mem_nhds h0O2
      rw [hB]
      filter_upwards [h1, h3, h4, h5] with c a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
    have himage : Ξ '' B ∈ 𝓝 (Ξ 0) := by
      rw [← hmap]
      exact image_mem_map hB0
    have hΞ0 : Ξ 0 = (χ (F.act T (φ a0))).1 := by
      rw [hΞ, hΞf]
      show (χ (F.act T (F.act 0 (ι (q0 + L 0))))).1 = _
      rw [F.initial, map_zero, add_zero, hq0]
    have hW1 : (F.act T) ⁻¹' N ∈ 𝓝 (φ a0) :=
      (hFc T).continuousAt.preimage_mem_nhds (hNo.mem_nhds hTN)
    have hW2 : (fun z => (χ (F.act T z)).1) ⁻¹' (Ξ '' B) ∈ 𝓝 (φ a0) := by
      have h1 : ContinuousAt (fun z => (χ (F.act T z)).1) (φ a0) :=
        continuous_fst.continuousAt.comp ((hχs.continuousOn.continuousAt (hNo.mem_nhds hTN)).comp
          (hFc T).continuousAt)
      refine h1.preimage_mem_nhds ?_
      show Ξ '' B ∈ 𝓝 ((χ (F.act T (φ a0))).1)
      rw [← hΞ0]
      exact himage
    refine ⟨_, inter_mem hW1 hW2, fun z hz hzs => ?_⟩
    obtain ⟨c, hcB, hc⟩ := hz.2
    rw [hB] at hcB
    obtain ⟨hc1, hc2, hcU, hcO⟩ := hcB
    rw [hO2] at hcO
    have hyN : F.act T (F.act c.1 (ι (q0 + L c.2))) ∈ N := hcO
    have hys : F.act T (F.act c.1 (ι (q0 + L c.2))) ∈ stable F p :=
      hflowst T _ (hflowst c.1 _ (hstab _))
    have hzN : F.act T z ∈ N := hz.1
    have h1 := hgraph _ hyN hys
    have h2 := hgraph _ hzN (hflowst T z hzs)
    have h3 : (χ (F.act T (F.act c.1 (ι (q0 + L c.2))))).1 = (χ (F.act T z)).1 := by
      have hc' : Ξ c = (χ (F.act T z)).1 := hc
      rw [← hc', hΞ, hΞf]
    have h4 : χ (F.act T (F.act c.1 (ι (q0 + L c.2)))) = χ (F.act T z) :=
      Prod.ext h3 (by rw [h1, h2, h3])
    have h5 := congrArg (F.act (-T)) (hχinj hyN hzN h4)
    rw [flow_cancel, flow_cancel] at h5
    refine ⟨c.1, hc1, c.2, hcU, hc2, ?_⟩
    rw [hφσ _ hcU]
    exact h5.symm

/-! ### The statement -/

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f),
      IsMorseSmale F →
      ∀ (k m : ℕ), k + m = Module.finrank ℝ E →
      ∀ (A1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
        (A2 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ : ℝ),
        0 < μ → (∀ v, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) →
        (∀ w, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) →
      ∀ (g : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (δ : ℝ)
        (φ : PartialHomeomorph (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) X),
        0 < δ → ContDiff ℝ 1 g → g 0 = 0 → fderiv ℝ g 0 = 0 →
        LipschitzWith (μ / 16).toNNReal g → φ.source = Metric.ball 0 δ →
      ∀ r ∈ criticalLocus E f, morseIndex E f r = k → φ 0 = r →
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞
          φ φ.source →
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ∞
          φ.symm φ.target →
        (∀ (x : X) (T : ℝ), (∀ t ∈ Icc (0 : ℝ) T, F.act (-t) x ∈ φ.target) →
          ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => φ.symm (F.act (-s) x))
            ((A1 (φ.symm (F.act (-t) x)).1, A2 (φ.symm (F.act (-t) x)).2)
              + g (φ.symm (F.act (-t) x))) (Icc 0 T) t) →
      (∀ p ∈ criticalLocus E f, morseIndex E f p = k + 1 →
        ∀ a0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ,
        φ a0 ∈ stable F p → φ a0 ∈ unstable F r →
        (∀ t : ℝ, 0 ≤ t → F.act (-t) (φ a0) ∈ φ.target) →
        ∃ (σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))
          (U : Set (EuclideanSpace ℝ (Fin k))),
          IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin k)) ∈ U ∧ ContDiffOn ℝ 1 σ U ∧ σ 0 = a0 ∧
          (∀ a ∈ U, σ a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ ∧
            φ (σ a) ∈ stable F p) ∧
          (∀ (v : EuclideanSpace ℝ (Fin k))
            (w : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)),
            (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w ((A1 (w t).1, A2 (w t).2)
              + fderiv ℝ g (φ.symm (F.act (-t) (φ a0))) (w t)) (Ici 0) t) →
            w 0 = fderiv ℝ σ 0 v → Tendsto w atTop (𝓝 0) → v = 0) ∧
          ∀ κ : ℝ, 0 < κ → ∃ W ∈ 𝓝 (φ a0), ∀ z ∈ W, z ∈ stable F p →
            ∃ s : ℝ, |s| ≤ κ ∧ ∃ a ∈ U, ‖a‖ ≤ κ ∧ z = F.act s (φ (σ a))) ∧
      ∀ q ∈ criticalLocus E f, morseIndex E f q + 1 = k →
        ∀ b0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ,
        φ b0 ∈ unstable F q → φ b0 ∈ stable F r →
        (∀ t : ℝ, 0 ≤ t → F.act t (φ b0) ∈ φ.target) →
        ∃ (τ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))
          (U : Set (EuclideanSpace ℝ (Fin m))),
          IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin m)) ∈ U ∧ ContDiffOn ℝ 1 τ U ∧ τ 0 = b0 ∧
          (∀ a ∈ U, τ a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ ∧
            φ (τ a) ∈ unstable F q) ∧
          (∀ (v : EuclideanSpace ℝ (Fin m))
            (w : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)),
            (∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt w ((A1 (w t).1, A2 (w t).2)
              + fderiv ℝ g (φ.symm (F.act (-t) (φ b0))) (w t)) (Iic 0) t) →
            w 0 = fderiv ℝ τ 0 v → Tendsto w atBot (𝓝 0) → v = 0) ∧
          ∀ κ : ℝ, 0 < κ → ∃ W ∈ 𝓝 (φ b0), ∀ z ∈ W, z ∈ unstable F q →
            ∃ s : ℝ, |s| ≤ κ ∧ ∃ a ∈ U, ‖a‖ ≤ κ ∧ z = F.act s (φ (τ a)) := by
  intro E _ _ X _ _ M J f F hMS k m hkm A1 A2 μ _ _ _ g δ φ _ hg1 _ _ hLip hsrc r hr hidx hφ0
    hφs hφinv hODE
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  have hM : IsMorse E f := hMS.1
  have hf := hM.1
  constructor
  · intro p hp hpidx a0 ha0 hst hun hback
    exact side F hMS k m hkm
      ((A1.comp (ContinuousLinearMap.fst ℝ _ _)).prod (A2.comp (ContinuousLinearMap.snd ℝ _ _)))
      g δ φ hg1 _ hLip hsrc r hr hidx hφ0 hφs hφinv hODE p hp hpidx a0 ha0 hst hun hback
  intro q hq hqidx b0 hb0 hqu hrs hfwd
  -- the time reversed flow is a gradient flow of `-f`
  obtain ⟨G, hG⟩ : ∃ G : GradientFlow J (fun x => -f x), G.act = fun t x => F.act (-t) x := by
    refine ⟨{ act := fun t x => F.act (-t) x
              initial := fun x => by
                show F.act (-0) x = x
                rw [neg_zero]
                exact F.initial x
              compose := fun s t x => by
                show F.act (-(s + t)) x = F.act (-s) (F.act (-t) x)
                rw [neg_add]
                exact F.compose _ _ _
              smooth := ?_
              solves := ?_ }, rfl⟩
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun z : ℝ × X => (-z.1, z.2)) := (contMDiff_fst.neg).prod_mk contMDiff_snd
      exact F.smooth.comp h1
    · intro x
      have h1 : descentLine J f (fun s => F.act (-s) x) := by
        refine (descent_iff M J f _).mpr ?_
        have e : (fun t => F.act (- -t) x) = fun t => F.act t x := by
          funext t
          rw [neg_neg]
        rw [e]
        exact F.solves x
      intro s
      refine ⟨(h1 s).1, (h1 s).2.trans ?_⟩
      exact (gradient_neg (J := J) (f := f) _).symm
  have hcrit : ∀ x : X, x ∈ criticalLocus E (fun x => -f x) ↔ x ∈ criticalLocus E f := by
    intro x
    show fderiv ℝ (fun v : E => -f ((chartAt E x).symm v)) (chartAt E x x) = 0 ↔
      fderiv ℝ (fun v : E => f ((chartAt E x).symm v)) (chartAt E x x) = 0
    rw [fderiv_neg, neg_eq_zero]
  have hhess : ∀ x : X, hessian E (fun x => -f x) x = -hessian E f x := by
    intro x
    unfold hessian
    have e : fderiv ℝ (fun v : E => -f ((chartAt E x).symm v)) =
        fun y => -fderiv ℝ (fun v : E => f ((chartAt E x).symm v)) y := by
      funext y
      rw [fderiv_neg]
    rw [e]
    exact fderiv_neg
  have hindex : ∀ x ∈ criticalLocus E f,
      morseIndex E (fun x => -f x) x + morseIndex E f x = Module.finrank ℝ E := by
    intro x hx
    obtain ⟨k1, m1, h1, h2, -, h3, -⟩ := StableManifold.half hf x hx (hM.2 x hx) F
    have h4 : morseIndex E (fun x => -f x) x = m1 := by
      rw [← h3]
      unfold morseIndex negativeDimensions
      rw [hhess]
      rfl
    omega
  have hunst : ∀ x : X, unstable G x = stable F x := by
    intro x
    ext y
    show Tendsto (fun t => G.act t y) atBot (𝓝 x) ↔ Tendsto (fun t => F.act t y) atTop (𝓝 x)
    rw [hG, ← Filter.map_neg_atBot, Filter.tendsto_map'_iff]
    rfl
  have hstab : ∀ x : X, stable G x = unstable F x := by
    intro x
    ext y
    show Tendsto (fun t => G.act t y) atTop (𝓝 x) ↔ Tendsto (fun t => F.act t y) atBot (𝓝 x)
    rw [hG]
    exact tendsto_reverse (fun t => F.act t y) _
  have hdecTop : ∀ x, decaying G atTop x = decaying F atBot x := by
    intro x
    ext v
    unfold decaying
    rw [hG]
    exact tendsto_reverse (fun t => metric J (F.act t x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v)) _
  have hdecBot : ∀ x, decaying G atBot x = decaying F atTop x := by
    intro x
    ext v
    unfold decaying
    rw [hG, mem_setOf_eq, mem_setOf_eq, ← Filter.map_neg_atBot, Filter.tendsto_map'_iff]
    rfl
  have hGMS : IsMorseSmale G := by
    refine ⟨⟨hf.neg, fun x hx => ?_⟩, fun x hx y hy z hz => ?_⟩
    · rw [hhess]
      intro v w h
      exact hM.2 x ((hcrit x).mp hx) (neg_injective h)
    · rw [hunst, hstab] at hz
      have h1 := hMS.2 y ((hcrit y).mp hy) x ((hcrit x).mp hx) z ⟨hz.2, hz.1⟩
      unfold transverseTangents at h1 ⊢
      unfold leafTangent at h1 ⊢
      rw [hdecTop, hdecBot, sup_comm]
      exact h1
  -- the swapped chart
  obtain ⟨S, hS⟩ : ∃ S : Pt m k ≃L[ℝ] Pt k m, ∀ y, S y = y.swap :=
    ⟨ContinuousLinearEquiv.prodComm ℝ _ _, fun _ => rfl⟩
  have hSsymm : ∀ y : Pt k m, S.symm y = y.swap := fun y => by
    apply S.injective
    rw [S.apply_symm_apply, hS, Prod.swap_swap]
  have hSnorm : ∀ y : Pt m k, ‖S y‖ = ‖y‖ := fun y => by
    rw [hS]
    simp only [Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm]
  obtain ⟨φ', hφ'⟩ : ∃ φ' : PartialHomeomorph (Pt m k) X,
      φ' = S.toHomeomorph.transPartialHomeomorph φ := ⟨_, rfl⟩
  have hφ'v : ∀ y, φ' y = φ (S y) := fun y => by
    rw [hφ']
    rfl
  have hφ's : ∀ z, φ'.symm z = S.symm (φ.symm z) := fun z => by
    rw [hφ']
    rfl
  have hφ't : φ'.target = φ.target := by
    rw [hφ']
    rfl
  have hφ'src : φ'.source = S ⁻¹' φ.source := by
    rw [hφ']
    rfl
  have hsrc' : φ'.source = Metric.ball 0 δ := by
    rw [hφ'src, hsrc]
    ext y
    rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, hSnorm]
  obtain ⟨g', hg'⟩ : ∃ g' : Pt m k → Pt m k, g' = fun y => -(S.symm (g (S y))) := ⟨_, rfl⟩
  have hg'1 : ContDiff ℝ 1 g' := by
    rw [hg']
    exact (S.symm.contDiff.comp (hg1.comp S.contDiff)).neg
  have hg'Lip : LipschitzWith (μ / 16).toNNReal g' := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hLip.dist_le_mul (S x) (S y)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hSnorm] at h1
    rw [dist_eq_norm, dist_eq_norm, hg']
    show ‖-(S.symm (g (S x))) - -(S.symm (g (S y)))‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev, ← map_sub, ← hSnorm (S.symm _), S.apply_symm_apply]
    exact h1
  obtain ⟨A', hA'⟩ : ∃ A' : Pt m k →L[ℝ] Pt m k, ∀ y, A' y = (-(A2 y.1), -(A1 y.2)) :=
    ⟨(-(A2.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin k))))).prod
      (-(A1.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin k))))), fun _ => rfl⟩
  have hrev : ∀ y : Pt k m, S.symm (-((A1 y.1, A2 y.2) + g y)) =
      A' (S.symm y) + g' (S.symm y) := by
    intro y
    have e : S (S.symm y) = y := S.apply_symm_apply y
    rw [hA', hg']
    show _ = _ + -(S.symm (g (S (S.symm y))))
    rw [e, map_neg, map_add, neg_add]
    congr 1
    rw [hSsymm, hSsymm]
    rfl
  have hODE' : ∀ (x : X) (T : ℝ), (∀ t ∈ Icc (0 : ℝ) T, G.act (-t) x ∈ φ'.target) →
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => φ'.symm (G.act (-s) x))
        (A' (φ'.symm (G.act (-t) x)) + g' (φ'.symm (G.act (-t) x))) (Icc 0 T) t := by
    intro x T hx t ht
    have hGa : ∀ s, G.act (-s) x = F.act s x := fun s => by
      rw [hG]
      show F.act (- -s) x = F.act s x
      rw [neg_neg]
    have hshift : ∀ s, F.act (-s) (F.act T x) = F.act (T - s) x := fun s => by
      rw [← F.compose, neg_add_eq_sub]
    have hx' : ∀ s ∈ Icc (0 : ℝ) T, F.act (-s) (F.act T x) ∈ φ.target := fun s hs => by
      have h1 := hx (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [hGa, hφ't] at h1
      rw [hshift]
      exact h1
    have hmaps : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) := fun s hs => by
      refine ⟨?_, ?_⟩
      · change (0 : ℝ) ≤ T - s
        linarith [hs.2]
      · change T - s ≤ T
        linarith [hs.1]
    have h1 := hODE (F.act T x) T hx' (T - t) (hmaps ht)
    have h2 := h1.scomp t ((hasDerivWithinAt_id t (Icc 0 T)).const_sub T) hmaps
    have h3 := (S.symm : Pt k m →L[ℝ] Pt m k).hasFDerivAt.comp_hasDerivWithinAt t h2
    have e : ∀ s, F.act (-(T - s)) (F.act T x) = F.act s x := fun s => by
      rw [hshift, sub_sub_cancel]
    refine h3.congr_of_mem (fun s _ => ?_) ht |>.congr_deriv ?_
    · show φ'.symm (G.act (-s) x) = S.symm (φ.symm (F.act (-(T - s)) (F.act T x)))
      rw [e, hGa, hφ's]
    · rw [hGa, hφ's, e, neg_one_smul]
      exact hrev _
  have hb0' : S.symm b0 ∈ Metric.ball (0 : Pt m k) δ := by
    rw [mem_ball_zero_iff, ← hSnorm, S.apply_symm_apply]
    exact mem_ball_zero_iff.mp hb0
  have hφb : φ' (S.symm b0) = φ b0 := by rw [hφ'v, S.apply_symm_apply]
  have hr' : r ∈ criticalLocus E (fun x => -f x) := (hcrit r).mpr hr
  have hq' : q ∈ criticalLocus E (fun x => -f x) := (hcrit q).mpr hq
  have hir : morseIndex E (fun x => -f x) r = m := by
    have := hindex r hr
    omega
  have hiq : morseIndex E (fun x => -f x) q = m + 1 := by
    have := hindex q hq
    omega
  have hφ'0 : φ' 0 = r := by rw [hφ'v, map_zero, hφ0]
  have hφ'm : ContMDiffOn 𝓘(ℝ, Pt m k) 𝓘(ℝ, E) ∞ φ' φ'.source := by
    have h1 : ContMDiffOn 𝓘(ℝ, Pt m k) 𝓘(ℝ, E) ∞ (φ ∘ S) φ'.source :=
      hφs.comp S.contDiff.contMDiff.contMDiffOn (by rw [hφ'src])
    exact h1.congr fun y _ => hφ'v y
  have hφ'i : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Pt m k) ∞ φ'.symm φ'.target := by
    rw [hφ't]
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Pt m k) ∞ (S.symm ∘ φ.symm) φ.target :=
      S.symm.contDiff.contMDiff.comp_contMDiffOn hφinv
    exact h1.congr fun z _ => hφ's z
  have hback' : ∀ t : ℝ, 0 ≤ t → G.act (-t) (φ' (S.symm b0)) ∈ φ'.target := fun t ht => by
    rw [hφb, hφ't, hG]
    show F.act (- -t) (φ b0) ∈ φ.target
    rw [neg_neg]
    exact hfwd t ht
  obtain ⟨σ, U, hUo, hU0, hσs, hσ0, hσm, hσt, hσc⟩ := side G hGMS m k (by omega) A' g' δ φ' hg'1
    _ hg'Lip hsrc' r hr' hir hφ'0 hφ'm hφ'i hODE' q hq' hiq (S.symm b0) hb0'
    (by rw [hφb, hstab]; exact hqu) (by rw [hφb, hunst]; exact hrs) hback'
  obtain ⟨τ, hτ⟩ : ∃ τ : EuclideanSpace ℝ (Fin m) → Pt k m, τ = fun a => S (σ a) := ⟨_, rfl⟩
  have hφτ : ∀ a, φ (τ a) = φ' (σ a) := fun a => by rw [hτ, hφ'v]
  refine ⟨τ, U, hUo, hU0, ?_, ?_, fun a ha => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hτ]
    exact (S.contDiff.of_le le_top).comp_contDiffOn hσs
  · rw [hτ]
    show S (σ 0) = b0
    rw [hσ0, S.apply_symm_apply]
  · rw [hτ, mem_ball_zero_iff]
    show ‖S (σ a)‖ < δ
    rw [hSnorm]
    exact mem_ball_zero_iff.mp (hσm a ha).1
  · rw [hφτ, ← hstab]
    exact (hσm a ha).2
  · intro v w hw hw0 hwt
    have hσd : HasFDerivAt σ (fderiv ℝ σ 0) 0 :=
      ((hσs.contDiffAt (hUo.mem_nhds hU0)).differentiableAt le_rfl).hasFDerivAt
    have hτd : fderiv ℝ τ 0 v = S (fderiv ℝ σ 0 v) := by
      have h1 : HasFDerivAt τ ((S : Pt m k →L[ℝ] Pt k m).comp (fderiv ℝ σ 0)) 0 := by
        rw [hτ]
        exact (S : Pt m k →L[ℝ] Pt k m).hasFDerivAt.comp 0 hσd
      rw [h1.fderiv]
      rfl
    refine hσt v (fun t => S.symm (w (-t))) (fun t ht => ?_) ?_ ?_
    · have hmaps : MapsTo (fun s : ℝ => -s) (Ici 0) (Iic 0) := fun s hs => by
        change -s ≤ (0 : ℝ)
        have : 0 ≤ s := hs
        linarith
      have h1 := hw (-t) (hmaps ht)
      have h2 := h1.scomp t ((hasDerivWithinAt_id t (Ici 0)).neg) hmaps
      have h3 := (S.symm : Pt k m →L[ℝ] Pt m k).hasFDerivAt.comp_hasDerivWithinAt t h2
      refine h3.congr_deriv ?_
      have hbase : φ'.symm (G.act (-t) (φ' (S.symm b0))) = S.symm (φ.symm (F.act t (φ b0))) := by
        rw [hφ's, hφb, hG]
        show S.symm (φ.symm (F.act (- -t) (φ b0))) = _
        rw [neg_neg]
      have hDg : fderiv ℝ g' (S.symm (φ.symm (F.act t (φ b0)))) (S.symm (w (-t))) =
          -(S.symm (fderiv ℝ g (φ.symm (F.act t (φ b0))) (w (-t)))) := by
        have h4 : HasFDerivAt g' (-((S.symm : Pt k m →L[ℝ] Pt m k).comp
            ((fderiv ℝ g (S (S.symm (φ.symm (F.act t (φ b0)))))).comp
              (S : Pt m k →L[ℝ] Pt k m)))) (S.symm (φ.symm (F.act t (φ b0)))) := by
          rw [hg']
          exact ((S.symm : Pt k m →L[ℝ] Pt m k).hasFDerivAt.comp _
            (((hg1.differentiable le_rfl) _).hasFDerivAt.comp _
              (S : Pt m k →L[ℝ] Pt k m).hasFDerivAt)).neg
        rw [h4.fderiv]
        show -(S.symm (fderiv ℝ g (S (S.symm (φ.symm (F.act t (φ b0)))))
          (S (S.symm (w (-t)))))) = _
        rw [S.apply_symm_apply, S.apply_symm_apply]
      rw [hbase, hDg, neg_neg]
      rw [map_smul, neg_one_smul, map_add, neg_add]
      congr 1
      simp only [hA', hSsymm, ContinuousLinearEquiv.coe_coe]
      rfl
    · show S.symm (w (-0)) = fderiv ℝ σ 0 v
      rw [neg_zero, hw0, hτd, S.symm_apply_apply]
    · have h1 : Tendsto (fun t : ℝ => w (-t)) atTop (𝓝 0) :=
        (tendsto_reverse w (𝓝 0)).mpr hwt
      have h2 := ((S.symm : Pt k m →L[ℝ] Pt m k).continuous.tendsto 0).comp h1
      rw [map_zero] at h2
      exact h2
  · intro κ hκ
    have h1 := hσc κ hκ
    rw [hφb] at h1
    obtain ⟨W, hW, h2⟩ := h1
    refine ⟨W, hW, fun z hz hzq => ?_⟩
    obtain ⟨s, hs, a, ha, haκ, hz'⟩ := h2 z hz (by rw [hstab]; exact hzq)
    refine ⟨-s, by rwa [abs_neg], a, ha, haκ, ?_⟩
    rw [hφτ, hz', hG]

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Cross

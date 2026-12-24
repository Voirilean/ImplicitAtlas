import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport.Basic

/-!
Smooth coefficients of the asymptotic operator of a framed periodic orbit
(Pardon, C.1.6 and C.11.1): the linearized flow read in the periodic frame and the matrix of the
almost complex structure are smooth, the latter is one-periodic, and the transport starts at the
identity.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open ImplicitAtlas.Full.AN Set Filter
open ImplicitAtlas.Full.EL (OrbitFrame)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
  (mdifferentiableAt_chart contMDiffAt_chart_symm dsymm_dchart dchart_dsymm)
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-- A family of maps out of a finite-dimensional space is smooth if it is smooth on vectors. -/
theorem contDiffAt_clm_of_apply {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : ℝ → V →L[ℝ] W) (s : ℝ) (h : ∀ v, ContDiffAt ℝ ∞ (fun t => A t v) s) :
    ContDiffAt ℝ ∞ A s := by
  let b := Module.finBasis ℝ V
  let φ : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  have e : A = fun t => ∑ i, ContinuousLinearMap.smulRightL ℝ V W (φ i) (A t (b i)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.sum_apply]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [e]
  exact ContDiffAt.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ V W (φ i)).contDiff.contDiffAt.comp s (h (b i))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
  (I : ModelWithCorners ℝ E F) {M : Type} [TopologicalSpace M] [ChartedSpace F M]

section Chart

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- The fibre coordinate of the tangent bundle is the derivative of the chart. -/
theorem triv_snd (p : M) {q : M} (hq : q ∈ (extChartAt I p).source) (w : E) :
    ((trivializationAt E (TangentSpace I) p ⟨q, w⟩).2 : E) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) q w :=
  (DFunLike.congr_fun (mdifferentiableAt_chart p hq).mfderiv w).symm

theorem mfderiv_point (p : M) {a q : M} (h : a = q) (Y : E) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I p) a Y : E) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) q Y := by
  subst h
  rfl

/-- The derivative of a chart is a linear equivalence. -/
def chartEquiv (p : M) {q : M} (hq : q ∈ (extChartAt I p).source) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (mfderiv I 𝓘(ℝ, E) (extChartAt I p) q : E →L[ℝ] E)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p q) : E →L[ℝ] E)
    (fun X => (congrArg _ (mfderiv_point I p ((extChartAt I p).left_inv hq) X).symm).trans
      (dsymm_dchart (I := I) p ((extChartAt I p).map_source hq) X))
    (fun u => (mfderiv_point I p ((extChartAt I p).left_inv hq) _).symm.trans
      (dchart_dsymm (I := I) p ((extChartAt I p).map_source hq) u))

/-- A local coordinate vector field, cut off by a bump function, is smooth. -/
theorem smooth_localField [T2Space M] (p : M) (u : E) (f : SmoothBumpFunction I p) :
    ContMDiff I I.tangent ∞ (fun q => (⟨q, f q •
      (show E from mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p q) u)⟩ :
        TangentBundle I M)) := by
  intro q0
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hsrc0 : ∀ᶠ q in 𝓝 q0, q ∈ (extChartAt I q0).source :=
    (isOpen_extChartAt_source q0).mem_nhds (mem_extChartAt_source q0)
  by_cases hq0 : q0 ∈ tsupport f
  · have hp : q0 ∈ (extChartAt I p).source := by
      rw [extChartAt_source]
      exact f.tsupport_subset_chartAt_source hq0
    set τ : E → E := fun z => extChartAt I q0 ((extChartAt I p).symm z) with hτ
    have hchartq : ∀ {a b : M}, b ∈ (extChartAt I a).source →
        ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I a) b := by
      intro a b hb
      rw [extChartAt_source] at hb
      exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := a)).contMDiffAt
        ((chartAt F a).open_source.mem_nhds hb)
    have hτs : ContDiffAt ℝ ∞ τ (extChartAt I p q0) := by
      have h1 := contMDiffAt_chart_symm (I := I) p ((extChartAt I p).map_source hp)
      have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I q0)
          ((extChartAt I p).symm (extChartAt I p q0)) := by
        rw [(extChartAt I p).left_inv hp]
        exact hchartq (mem_extChartAt_source q0)
      exact (h2.comp _ h1).contDiffAt
    have hfd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ τ z u) (extChartAt I p q0) :=
      (hτs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hd : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun q => f q • fderiv ℝ τ (extChartAt I p q) u) q0 :=
      f.contMDiff.contMDiffAt.smul (hfd.contMDiffAt.comp q0 (hchartq hp))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hsrc0, (isOpen_extChartAt_source p).mem_nhds hp] with q hq hqp
    rw [triv_snd I q0 hq]
    have hz := (extChartAt I p).map_source hqp
    have h1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p q) :=
      (contMDiffAt_chart_symm (I := I) p hz).mdifferentiableAt (by norm_num)
    have h2 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I q0)
        ((extChartAt I p).symm (extChartAt I p q)) := by
      rw [(extChartAt I p).left_inv hqp]
      exact mdifferentiableAt_chart q0 hq
    have h3 := mfderiv_comp (extChartAt I p q) h2 h1
    rw [mfderiv_eq_fderiv] at h3
    have h4 : fderiv ℝ τ (extChartAt I p q) u =
        mfderiv I 𝓘(ℝ, E) (extChartAt I q0) q
          (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p q) u) :=
      (DFunLike.congr_fun h3 u).trans
        (mfderiv_point I q0 ((extChartAt I p).left_inv hqp) _)
    rw [h4]
    exact (mfderiv I 𝓘(ℝ, E) (extChartAt I q0) q).map_smul (f q) _
  · have h0 : ∀ᶠ q in 𝓝 q0, f q = 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hq0] with q hq
      exact image_eq_zero_of_nmem_tsupport hq
    have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun _ : M => (0 : E)) q0 := contMDiffAt_const
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [h0, hsrc0] with q hq hqs
    rw [triv_snd I q0 hqs, hq, zero_smul]
    exact (mfderiv I 𝓘(ℝ, E) (extChartAt I q0) q).map_zero

/-- The fibre coordinate of a smooth curve in the tangent bundle is smooth. -/
theorem smooth_coord (γ : ℝ → M) (X : ℝ → E) (s0 : ℝ)
    (h : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun t => (⟨γ t, X t⟩ : TangentBundle I M)) s0) :
    ContDiffAt ℝ ∞ (fun t => (mfderiv I 𝓘(ℝ, E) (extChartAt I (γ s0)) (γ t) (X t) : E)) s0 := by
  rw [Bundle.contMDiffAt_totalSpace] at h
  have hγ : ContinuousAt γ s0 := h.1.continuousAt
  have h2 := h.2.contDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hγ.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := I) (γ s0)).mem_nhds (mem_extChartAt_source _))] with t ht
  exact (triv_snd I (γ s0) ht (X t)).symm

/-- The almost complex structure in the chart, along a smooth curve. -/
theorem smooth_complexCoord [T2Space M] (J : AlmostComplexStructure I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (s0 : ℝ) (u : E) :
    ContDiffAt ℝ ∞ (fun t => (mfderiv I 𝓘(ℝ, E) (extChartAt I (γ s0)) (γ t)
      (J.endo (γ t) (mfderiv 𝓘(ℝ, E) I (extChartAt I (γ s0)).symm
        (extChartAt I (γ s0) (γ t)) u)) : E)) s0 := by
  set p := γ s0 with hp
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction I p) := inferInstance
  set Y : ∀ q : M, TangentSpace I q := fun q => f q •
    (show E from mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p q) u) with hY
  have hJY := J.smooth Y (smooth_localField I p u f)
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨γ t, J.endo (γ t) (Y (γ t))⟩ : TangentBundle I M)) s0 :=
    (hJY.comp hγ) s0
  have h := smooth_coord I γ (fun t => J.endo (γ t) (Y (γ t))) s0 hc
  rw [← hp] at h
  refine h.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ t in 𝓝 s0, f (γ t) = 1 := by
    have h2 : ∀ᶠ q in 𝓝 (γ s0), f q = 1 := by
      rw [← hp]
      exact f.eventuallyEq_one
    exact (hγ.continuous.continuousAt (x := s0)).eventually h2
  filter_upwards [h1] with t ht
  have e : (Y (γ t) : E) =
      mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p (γ t)) u := by
    show f (γ t) • _ = _
    rw [ht]
    exact one_smul ℝ _
  exact congrArg (fun w : E => (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t)
    (J.endo (γ t) w) : E)) e.symm

end Chart

theorem geometryCoefficients {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (_hb : ∀ t, Function.Bijective (G.transport t)) :
    ContDiff ℝ ∞ (fun t : ℝ => G.transport t) ∧
    ContDiff ℝ ∞ (fun t : ℝ => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)) ∧
    Function.Periodic (fun t : ℝ => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)) 1 ∧
    G.transport 0 = ContinuousLinearMap.id ℝ V := by
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  have hflow : ∀ a : ℝ × M, a ∈ G.region →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry G.flow) a := fun a ha =>
    G.smooth.contMDiffAt (G.opened.mem_nhds ha)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
    intro t
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun r : ℝ => G.flow r (γ 0)) t :=
      ContMDiffAt.comp (f := fun r : ℝ => (r, γ 0)) t (hflow _ (G.along t))
        (contMDiffAt_id.prod_mk contMDiffAt_const)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    exact (G.trajectory r).symm
  have key : ∀ s0 : ℝ, ContDiffAt ℝ ∞ (fun t : ℝ => G.transport t) s0 ∧
      ContDiffAt ℝ ∞ (fun t : ℝ => (G.frame t).symm.toContinuousLinearMap.comp
        ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)) s0 := by
    intro s0
    set p := γ s0 with hp
    set x0 := γ 0 with hx0
    set e0 := extChartAt I x0 with he0
    set y0 := e0 x0 with hy0
    have hy0t : y0 ∈ e0.target := mem_extChartAt_target x0
    have hψ0 : e0.symm y0 = x0 := e0.left_inv (mem_extChartAt_source x0)
    have hsrc : ∀ᶠ t in 𝓝 s0, γ t ∈ (extChartAt I p).source :=
      (hγ.continuous.continuousAt (x := s0)).preimage_mem_nhds
        ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
    -- the frame in the chart
    let Φ : ℝ → V →L[ℝ] E := fun t =>
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) : E →L[ℝ] E).comp
        ((G.frame t).toContinuousLinearMap : V →L[ℝ] E)
    have hΦ : ContDiffAt ℝ ∞ Φ s0 := contDiffAt_clm_of_apply Φ s0 fun v =>
      smooth_coord I γ (fun t => G.frame t v) s0 (G.frameSmooth v s0)
    have hΨ : ∀ t, γ t ∈ (extChartAt I p).source →
        ∃ Ψ : V ≃L[ℝ] E, (Ψ : V →L[ℝ] E) = Φ t := by
      intro t ht
      refine ⟨(show V ≃L[ℝ] E from G.frame t).trans (chartEquiv I p ht), ?_⟩
      apply ContinuousLinearMap.ext
      intro v
      rfl
    have hinv : ContDiffAt ℝ ∞ (fun t => (Φ t).inverse) s0 := by
      obtain ⟨Ψ, hΨ0⟩ := hΨ s0 (mem_extChartAt_source p)
      have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := V) (M₂ := E))
          (Φ s0) := by
        rw [← hΨ0]
        exact contDiffAt_map_inverse Ψ
      exact h.comp s0 hΦ
    have hcancel : ∀ t, γ t ∈ (extChartAt I p).source → ∀ v, (Φ t).inverse (Φ t v) = v := by
      intro t ht v
      obtain ⟨Ψ, hΨt⟩ := hΨ t ht
      rw [← hΨt, ContinuousLinearMap.inverse_equiv]
      exact Ψ.symm_apply_apply v
    -- the flow derivative in the chart
    set g := fun b : ℝ × E => extChartAt I p (G.flow b.1 (e0.symm b.2)) with hgdef
    have hg : ContDiffAt ℝ ∞ g (s0, y0) := by
      have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
          (fun b : ℝ × E => (b.1, e0.symm b.2)) (s0, y0) :=
        contMDiffAt_fst.prod_mk (ContMDiffAt.comp (f := Prod.snd) (s0, y0)
          (contMDiffAt_chart_symm (I := I) x0 hy0t) contMDiffAt_snd)
      have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
          (fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) (s0, y0) :=
        ContMDiffAt.comp (f := fun b : ℝ × E => (b.1, e0.symm b.2)) (s0, y0)
          (hflow _ (show (s0, e0.symm y0) ∈ G.region by rw [hψ0]; exact G.along s0)) hm
      have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (G.flow s0 (e0.symm y0)) := by
        have h : G.flow s0 (e0.symm y0) ∈ (chartAt F p).source := by
          rw [hψ0, G.trajectory s0]
          exact mem_chart_source F p
        exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).contMDiffAt
          ((chartAt F p).open_source.mem_nhds h)
      have hcomp := ContMDiffAt.comp (f := fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) (s0, y0)
        hc hf
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
      exact hcomp.contDiffAt
    set W : ℝ → E →L[ℝ] E := fun t =>
      (fderiv ℝ g (t, y0)).comp (ContinuousLinearMap.inr ℝ ℝ E) with hWdef
    have hW : ContDiffAt ℝ ∞ W s0 := by
      have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) (s0, y0) := hg.fderiv_right (m := ∞) (by simp)
      have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ g (t, y0)) s0 :=
        h1.comp s0 (contDiffAt_id.prod contDiffAt_const)
      exact h2.clm_comp contDiffAt_const
    have hWeq : ∀ᶠ t in 𝓝 s0, ∀ w : E, W t w =
        mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (mfderiv I I (G.flow t) x0 w) := by
      have hd : ∀ᶠ b in 𝓝 (s0, y0), DifferentiableAt ℝ g b := by
        have h1 : ContDiffAt ℝ 1 g (s0, y0) := hg.of_le (by exact_mod_cast le_top)
        filter_upwards [h1.eventually (by simp)] with b hb
        exact hb.differentiableAt le_rfl
      have hd' : ∀ᶠ t in 𝓝 s0, DifferentiableAt ℝ g (t, y0) :=
        (continuousAt_id.prod continuousAt_const : ContinuousAt (fun t : ℝ => (t, y0)) s0).eventually
          hd
      filter_upwards [hd', hsrc] with t ht hts w
      have hfl : MDifferentiableAt I I (G.flow t) x0 :=
        (ContMDiffAt.comp (f := fun x' => (t, x')) x0 (hflow _ (G.along t))
          (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt (by norm_num)
      have hec : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (G.flow t x0) :=
        mdifferentiableAt_chart p (by rw [G.trajectory t]; exact hts)
      have hcomp := mfderiv_comp x0 hec hfl
      have hm := (hec.comp x0 hfl).mfderiv
      rw [I.range_eq_univ, fderivWithin_univ] at hm
      have hslice : fderiv ℝ (fun y => g (t, y)) y0 = W t :=
        (ht.hasFDerivAt.comp y0 (hasFDerivAt_prod_mk_right t y0)).fderiv
      calc W t w = fderiv ℝ (fun y => g (t, y)) y0 w := by rw [hslice]
        _ = mfderiv I 𝓘(ℝ, E) (extChartAt I p ∘ G.flow t) x0 w :=
          (DFunLike.congr_fun hm w).symm
        _ = mfderiv I 𝓘(ℝ, E) (extChartAt I p) (G.flow t x0)
              (mfderiv I I (G.flow t) x0 w) := DFunLike.congr_fun hcomp w
        _ = _ := mfderiv_point I p (G.trajectory t) _
    constructor
    · refine contDiffAt_clm_of_apply _ s0 fun v => ?_
      have h : ContDiffAt ℝ ∞ (fun t => (Φ t).inverse (W t (G.frame 0 v))) s0 :=
        hinv.clm_apply (hW.clm_apply contDiffAt_const)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hWeq, hsrc] with t ht hts
      have e : W t (G.frame 0 v) = Φ t (G.transport t v) := by
        refine (ht _).trans ?_
        refine congrArg (fun z : E => (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) z : E)) ?_
        exact ((G.frame t).apply_symm_apply
          (mfderiv I I (G.flow t) x0 (G.frame 0 v))).symm
      rw [e, hcancel t hts]
    · refine contDiffAt_clm_of_apply _ s0 fun v => ?_
      set K : ℝ → E →L[ℝ] E := fun t =>
        (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) : E →L[ℝ] E).comp
          ((J.endo (γ t) : E →L[ℝ] E).comp
            (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p (γ t)) : E →L[ℝ] E))
        with hKdef
      have hK : ContDiffAt ℝ ∞ K s0 := contDiffAt_clm_of_apply K s0 fun u =>
        smooth_complexCoord I J γ hγ s0 u
      have h : ContDiffAt ℝ ∞ (fun t => (Φ t).inverse (K t (Φ t v))) s0 :=
        hinv.clm_apply (hK.clm_apply (hΦ.clm_apply contDiffAt_const))
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hsrc] with t hts
      have e : K t (Φ t v) = Φ t ((G.frame t).symm (J.endo (γ t) (G.frame t v))) := by
        have h1 : (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p (γ t))
            (Φ t v) : E) = G.frame t v :=
          (chartEquiv I p hts).symm_apply_apply (show E from G.frame t v)
        refine congrArg (fun z : E => (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) z : E)) ?_
        refine (congrArg (fun z : E => (J.endo (γ t) z : E)) h1).trans ?_
        exact ((G.frame t).apply_symm_apply (J.endo (γ t) (G.frame t v))).symm
      show (G.frame t).symm (J.endo (γ t) (G.frame t v)) = (Φ t).inverse (K t (Φ t v))
      rw [e, hcancel t hts]
  refine ⟨contDiff_iff_contDiffAt.2 fun s => (key s).1,
    contDiff_iff_contDiffAt.2 fun s => (key s).2, ?_, ?_⟩
  · intro t
    have hf : ∀ v, (G.frame (t+1) v : E) = (G.frame t v : E) := fun v =>
      congrArg (fun z : TangentBundle I M => (show E from z.2)) (G.framePeriodic t v)
    have hs : ∀ w : E, ((G.frame (t+1)).symm w : V) = (G.frame t).symm w := fun w => by
      apply (G.frame (t+1)).injective
      refine ((G.frame (t+1)).apply_symm_apply w).trans ?_
      exact ((hf _).trans ((G.frame t).apply_symm_apply w)).symm
    have hJ : ∀ w : E, (J.endo (γ (t+1)) w : E) = J.endo (γ t) w := fun w =>
      congrArg (fun q => (show E from J.endo q w)) (G.periodic t)
    apply ContinuousLinearMap.ext
    intro v
    show (G.frame (t+1)).symm (J.endo (γ (t+1)) (G.frame (t+1) v)) =
      (G.frame t).symm (J.endo (γ t) (G.frame t v))
    exact (hs _).trans (congrArg (G.frame t).symm
      ((hJ _).trans (congrArg (fun w : E => (show E from J.endo (γ t) w)) (hf v))))
  · have hev : (G.flow 0) =ᶠ[𝓝 (γ 0)] id := by
      have h1 : ContinuousAt (fun x : M => ((0 : ℝ), x)) (γ 0) :=
        continuousAt_const.prod continuousAt_id
      filter_upwards [h1.preimage_mem_nhds (G.opened.mem_nhds (G.along 0))] with x hx
      exact G.start x hx
    have hd : ∀ w : E, (mfderiv I I (G.flow 0) (γ 0) w : E) = w := fun w => by
      have h := hev.mfderiv_eq (I := I) (I' := I)
      rw [mfderiv_id] at h
      exact DFunLike.congr_fun h w
    apply ContinuousLinearMap.ext
    intro v
    show (G.frame 0).symm (mfderiv I I (G.flow 0) (γ 0) (G.frame 0 v)) = v
    exact (congrArg (G.frame 0).symm (hd _)).trans ((G.frame 0).symm_apply_apply v)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

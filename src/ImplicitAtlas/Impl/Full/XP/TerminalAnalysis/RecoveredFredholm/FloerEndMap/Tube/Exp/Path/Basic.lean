import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.ExpChart.Basic

noncomputable section
set_option maxHeartbeats 2000000
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp

abbrev SmoothFrame (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
    (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)) : Prop :=
  letI := T.σ.manifold
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
    (fun z : ℝ × (Fin n → ℝ) =>
      (⟨p.loop (z.1 : FloerTime), frame (z.1 : FloerTime) z.2⟩ : TangentBundle T.I T.M))

structure TubePath (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
    (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)) where
  exp : FloerTime → (Fin n → ℝ) → T.M
  center : ∀ t, exp t 0 = p.loop t
  smoothNear : ∀ t : ℝ, ∀ᶠ z in 𝓝 (t, (0 : Fin n → ℝ)),
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I ∞
      (fun z : ℝ × (Fin n → ℝ) => exp (z.1 : FloerTime) z.2) z
  vertical : ∀ t : FloerTime,
    HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) T.I (exp t) 0 (frame t).toContinuousLinearMap



open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.ExpChart (exists_periodic_partition)

/-- The geometric data used by the finite-chart construction in `Asymptotic.ExpChart`.
No Hamiltonian, almost complex structure, inner product on V or transport operator enters. -/
structure LocalFrame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] {I : ModelWithCorners ℝ E F} {M : Type}
    [TopologicalSpace M] [ChartedSpace F M] (σ : SymplecticStructure I M)
    (γ : ℝ → M) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  frame : ℝ → V ≃L[ℝ] E
  periodic : Function.Periodic γ 1
  framePeriodic : ∀ t v, (⟨γ (t + 1), frame (t + 1) v⟩ : TangentBundle I M) =
    (⟨γ t, frame t v⟩ : TangentBundle I M)
  frameSmooth : ∀ v, letI := σ.manifold
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨γ t, frame t v⟩ : TangentBundle I M))

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SymplecticStructure I M} {γ : ℝ → M} (G : LocalFrame σ γ V)

/-- The orbit frame, with values in the model space. -/
def frameE (t : ℝ) : V ≃L[ℝ] E := G.frame t

/-- The frame vector `frame t v`, read in the chart centred at `γ s`. -/
def vel (s t : ℝ) : V →L[ℝ] E :=
  (mfderiv I 𝓘(ℝ, E) (extChartAt I (γ s)) (γ t) : E →L[ℝ] E).comp
    (frameE G t : V →L[ℝ] E)

theorem vel_periodic (s : ℝ) (t : ℝ) (v : V) : vel G s (t + 1) v = vel G s t v := by
  let Φ : TangentBundle I M → E := fun p =>
    (mfderiv I 𝓘(ℝ, E) (extChartAt I (γ s)) p.proj p.2 : E)
  exact congrArg Φ (G.framePeriodic t v)

include G in
theorem contMDiff_orbit : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
  letI := σ.manifold
  exact (Bundle.contMDiff_proj (TangentSpace I)).comp (G.frameSmooth 0)

theorem contMDiffAt_vel_apply (s : ℝ) (u : V) {t0 : ℝ}
    (h : γ t0 ∈ (extChartAt I (γ s)).source) [I.Boundaryless] :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => vel G s t u) t0 := by
  letI := σ.manifold
  set S := (chartAt F (γ s)).source with hSdef
  have hS : IsOpen S := (chartAt F (γ s)).open_source
  have h0 : γ t0 ∈ S := by rwa [extChartAt_source] at h
  have hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I (γ s)) S := contMDiffOn_extChartAt
  have hT := hφ.contMDiffOn_tangentMapWithin (m := ∞) (by exact le_rfl) hS.uniqueMDiffOn
  have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' S : Set (TangentBundle I M)) :=
    hS.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞
      (fun t => tangentMapWithin I 𝓘(ℝ, E) (extChartAt I (γ s)) S
        (⟨γ t, G.frame t u⟩ : TangentBundle I M)) t0 :=
    (hT.contMDiffAt (hopen.mem_nhds (x := ⟨γ t0, G.frame t0 u⟩) h0)).comp t0
      (G.frameSmooth u t0)
  have h2 := (Bundle.contMDiffAt_totalSpace _ _).1 hg
  have h3 := h2.2
  simp only [trivializationAt_model_space_apply] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(hS.preimage (contMDiff_orbit G).continuous).mem_nhds h0] with t ht
  change (mfderiv I 𝓘(ℝ, E) (extChartAt I (γ s)) (γ t) (G.frame t u) : E)
    = (mfderivWithin I 𝓘(ℝ, E) (extChartAt I (γ s)) S (γ t) (G.frame t u) : E)
  rw [mfderivWithin_of_isOpen hS ht]

theorem contMDiffAt_vel (s : ℝ) {p : ℝ × V} (h : γ p.1 ∈ (extChartAt I (γ s)).source)
    [I.Boundaryless] :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞ (fun q : ℝ × V => vel G s q.1 q.2) p := by
  let b := Module.finBasis ℝ V
  have hsum : (fun q : ℝ × V => vel G s q.1 q.2)
      = fun q => ∑ j, (b.coord j).toContinuousLinearMap q.2 • vel G s q.1 (b j) := by
    funext q
    conv_lhs => rw [← b.sum_repr q.2]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  rw [hsum]
  refine contMDiffAt_finset_sum fun j _ => ?_
  refine ContMDiffAt.smul ?_ ?_
  · exact ((b.coord j).toContinuousLinearMap.contMDiff.contMDiffAt).comp p contMDiffAt_snd
  · exact (contMDiffAt_vel_apply G s (b j) h).comp p contMDiffAt_fst

variable (lam : ℝ → ℝ → ℝ)

/-- Successive translations in the charts centred at `γ s`, `s ∈ l`. -/
def path : List ℝ → ℝ → V → M
  | [], t, _ => γ t
  | s :: l, t, v =>
      if lam s t = 0 then path l t v
      else (extChartAt I (γ s)).symm
        (extChartAt I (γ s) (path l t v) + lam s t • vel G s t v)

variable (hlam : ∀ s, ContDiff ℝ ∞ (lam s)) (hper : ∀ s, Function.Periodic (lam s) 1)
  (hsupp : ∀ s, ∀ t ∈ tsupport (lam s), γ t ∈ (extChartAt I (γ s)).source)

include hsupp in
theorem path_zero (l : List ℝ) (t : ℝ) : path G lam l t 0 = γ t := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    by_cases h : lam s t = 0
    · simp only [path, h, if_true, ih]
    · have hsrc := hsupp s t (subset_tsupport _ h)
      simp only [path, h, if_false, ih, map_zero, smul_zero, add_zero]
      exact (extChartAt I (γ s)).left_inv hsrc

include hper in
theorem path_periodic (l : List ℝ) (t : ℝ) (v : V) :
    path G lam l (t + 1) v = path G lam l t v := by
  induction l with
  | nil => exact G.periodic t
  | cons s l ih => simp only [path, hper s t, ih, vel_periodic]

include hlam hsupp in
theorem path_smooth [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E] (l : List ℝ) (t0 : ℝ) :
    ∀ᶠ p in 𝓝 (t0, (0 : V)),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (fun q : ℝ × V => path G lam l q.1 q.2) p := by
  induction l with
  | nil =>
    refine Eventually.of_forall fun p => ?_
    exact ((contMDiff_orbit G) p.1).comp p contMDiffAt_fst
  | cons s l ih =>
    by_cases ht : t0 ∈ tsupport (lam s)
    swap
    · have hopen : IsOpen ((Prod.fst : ℝ × V → ℝ) ⁻¹' (tsupport (lam s))ᶜ) :=
        (isClosed_tsupport _).isOpen_compl.preimage continuous_fst
      filter_upwards [ih, hopen.eventually_mem (x := (t0, (0 : V))) ht] with p hp hp'
      refine hp.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hp'] with q hq
      have : lam s q.1 = 0 := image_eq_zero_of_nmem_tsupport hq
      simp only [path, this, if_true]
    · set φ := extChartAt I (γ s) with hφ
      set y : ℝ × V → M := fun q => path G lam l q.1 q.2 with hy
      set g : ℝ × V → E := fun q => φ (y q) + lam s q.1 • vel G s q.1 q.2 with hg
      have hsrc : γ t0 ∈ φ.source := hsupp s t0 ht
      have hsrcopen : IsOpen φ.source := isOpen_extChartAt_source _
      have hy0 : y (t0, 0) = γ t0 := path_zero G lam hsupp l t0
      have hyc : ContinuousAt y (t0, 0) := ih.self_of_nhds.continuousAt
      have h1 : ∀ᶠ p in 𝓝 (t0, (0 : V)), y p ∈ φ.source :=
        hyc.preimage_mem_nhds (hsrcopen.mem_nhds (by rw [hy0]; exact hsrc))
      have h2 : ∀ᶠ p in 𝓝 (t0, (0 : V)), γ p.1 ∈ φ.source :=
        (hsrcopen.preimage ((contMDiff_orbit G).continuous.comp continuous_fst)).mem_nhds hsrc
      have hgs : ∀ p : ℝ × V, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ y p →
          γ p.1 ∈ φ.source → y p ∈ φ.source →
          ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞ g p := by
        intro p hp hγp hyp
        have hchart : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (y p) :=
          contMDiffAt_extChartAt' (by rwa [hφ, extChartAt_source] at hyp)
        have hl : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × V => lam s q.1) p :=
          ((hlam s).contMDiff p.1).comp p contMDiffAt_fst
        exact (hchart.comp p hp).add (hl.smul (contMDiffAt_vel G s hγp))
      have h3 : ∀ᶠ p in 𝓝 (t0, (0 : V)), g p ∈ φ.target := by
        have hcont : ContinuousAt g (t0, 0) :=
          (hgs _ ih.self_of_nhds hsrc (by rw [hy0]; exact hsrc)).continuousAt
        have hg0 : g (t0, 0) = φ (γ t0) := by
          simp only [hg, hy0, map_zero, smul_zero, add_zero]
        refine hcont.preimage_mem_nhds ((isOpen_extChartAt_target (γ s)).mem_nhds ?_)
        rw [hg0]
        exact φ.map_source hsrc
      filter_upwards [ih, h1.eventually_nhds, h2, h3] with p hp hp1 hp2 hp3
      have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (fun q => φ.symm (g q)) p :=
        (contMDiffAt_chart_symm (γ s) hp3).comp p (hgs p hp hp2 hp1.self_of_nhds)
      refine hf.congr_of_eventuallyEq ?_
      filter_upwards [hp1] with q hq
      by_cases h : lam s q.1 = 0
      · simp only [path, h, if_true, hg, zero_smul, add_zero]
        exact (φ.left_inv hq).symm
      · simp only [path, h, if_false, hg, hy, hφ]

include hsupp in
theorem path_deriv [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (l : List ℝ) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, V) I (fun v => path G lam l t v) 0
      ((l.map fun s => lam s t).sum • (frameE G t : V →L[ℝ] E)) := by
  induction l with
  | nil =>
    have h : HasMFDerivAt 𝓘(ℝ, V) I (fun _ : V => γ t) 0 (0 : V →L[ℝ] E) :=
      hasMFDerivAt_const (I := 𝓘(ℝ, V)) (I' := I) (γ t) (0 : V)
    simp only [List.map_nil, List.sum_nil, zero_smul]
    exact h
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases h : lam s t = 0
    · have hfun : (fun v => path G lam (s :: l) t v) = fun v => path G lam l t v := by
        funext v
        simp only [path, h, if_true]
      rw [hfun, h, zero_add]
      exact ih
    set c := (l.map fun s => lam s t).sum with hc
    set φ := extChartAt I (γ s) with hφ
    set y : V → M := fun v => path G lam l t v with hy
    have hsrc : γ t ∈ φ.source := hsupp s t (subset_tsupport _ h)
    have hy0 : y 0 = γ t := path_zero G lam hsupp l t
    set D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ (γ t) with hD
    have hφd : HasMFDerivAt I 𝓘(ℝ, E) φ (y 0) D := by
      rw [hy0]
      exact (mdifferentiableAt_chart (γ s) hsrc).hasMFDerivAt
    have h2 : HasFDerivAt (fun v => φ (y v)) (D.comp (c • (frameE G t : V →L[ℝ] E))) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hφd.comp (0 : V) ih)
    have h4 : HasFDerivAt (fun v => φ (y v) + lam s t • vel G s t v)
        (D.comp (c • (frameE G t : V →L[ℝ] E)) + lam s t • vel G s t) 0 :=
      h2.add ((vel G s t).hasFDerivAt.const_smul (lam s t))
    set z := φ (γ t) with hz
    have hzt : z ∈ φ.target := φ.map_source hsrc
    set Ds : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I φ.symm z with hDs
    have h40 : φ (y 0) + lam s t • vel G s t 0 = z := by
      rw [hy0, map_zero, smul_zero, add_zero]
    have h5 : HasMFDerivAt 𝓘(ℝ, E) I φ.symm (φ (y 0) + lam s t • vel G s t 0) Ds := by
      rw [h40]
      exact ((contMDiffAt_chart_symm (γ s) hzt).mdifferentiableAt (by norm_num)).hasMFDerivAt
    have h6 := h5.comp (0 : V) h4.hasMFDerivAt
    have hfun : (fun v => path G lam (s :: l) t v)
        = φ.symm ∘ fun v => φ (y v) + lam s t • vel G s t v := by
      funext v
      simp only [path, h, if_false, Function.comp_apply, hy, hφ]
    have hinv : ∀ X : E, Ds (D X) = X := by
      intro X
      have key : ∀ q : M, q = γ t →
          (mfderiv I 𝓘(ℝ, E) φ q X : E) = D X := by
        rintro q rfl
        rfl
      have := dsymm_dchart (γ s) hzt X
      rw [key _ (φ.left_inv hsrc)] at this
      exact this
    have hder : Ds.comp (D.comp (c • (frameE G t : V →L[ℝ] E)) + lam s t • vel G s t)
        = (lam s t + c) • (frameE G t : V →L[ℝ] E) := by
      refine ContinuousLinearMap.ext fun v => ?_
      change Ds (D (c • (frameE G t : V →L[ℝ] E) v)
          + lam s t • D ((frameE G t : V →L[ℝ] E) v))
        = (lam s t + c) • (frameE G t : V →L[ℝ] E) v
      rw [← D.map_smul, ← D.map_add, hinv, add_smul, add_comm]
    rw [hfun, ← hder]
    exact h6


end Chart

/-- The quotient time identifies consecutive turns. -/
private theorem turn_eq (t : ℝ) : ((t + 1 : ℝ) : FloerTime) = (t : FloerTime) := by
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- Real-lift geometric construction, descending by the proved periodicity. -/
theorem tubePathOfFrame :
    ∀ (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
      (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)),
    SmoothFrame T p n frame → Nonempty (TubePath T p n frame) := by
  intro T p n frame hf
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  letI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let γ : ℝ → T.M := fun t => p.loop (t : FloerTime)
  let G : LocalFrame T.σ γ (Fin n → ℝ) := {
    frame := fun t => frame (t : FloerTime)
    periodic := fun t => congrArg p.loop (turn_eq t)
    framePeriodic := by
      intro t v
      change (⟨p.loop ((t + 1 : ℝ) : FloerTime), frame ((t + 1 : ℝ) : FloerTime) v⟩ : TangentBundle T.I T.M) =
        (⟨p.loop (t : FloerTime), frame (t : FloerTime) v⟩ : TangentBundle T.I T.M)
      rw [turn_eq]
    frameSmooth := by
      intro v
      exact (hf.comp ((contMDiff_id).prod_mk contMDiff_const)) }
  obtain ⟨l, lam, hlam, hper, hsupp, hsum⟩ := exists_periodic_partition γ
    (contMDiff_orbit G).continuous G.periodic (fun s => (extChartAt T.I (γ s)).source)
    (fun s => isOpen_extChartAt_source _) (fun s => mem_extChartAt_source _)
  let e : ℝ → (Fin n → ℝ) → T.M := path G lam l
  have hper_e : Function.Periodic e 1 := fun t => funext fun v => path_periodic G lam hper l t v
  let ee : FloerTime → (Fin n → ℝ) → T.M := hper_e.lift
  have he : ∀ t : ℝ, ee (t : FloerTime) = e t := fun t => rfl
  have hs : ∀ t : FloerTime, ∃ r : ℝ, (r : FloerTime) = t := QuotientAddGroup.mk_surjective
  refine ⟨{ exp := ee, center := ?_, smoothNear := ?_, vertical := ?_ }⟩
  · intro t
    obtain ⟨r, rfl⟩ := hs t
    rw [he]
    exact path_zero G lam hsupp l r
  · intro t
    have h := path_smooth G lam hlam hsupp l t
    simpa only [he] using h
  · intro t
    obtain ⟨r, rfl⟩ := hs t
    rw [he]
    have h := path_deriv G lam hsupp l r
    rw [hsum, one_smul] at h
    exact h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp

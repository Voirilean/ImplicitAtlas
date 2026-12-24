import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport.Basic

/-!
# Periodic exponential coordinates along a framed periodic orbit (Pardon C.11)

Only the properties recorded in `OrbitFrame.IsExpChart` are needed, so instead of a
Riemannian exponential map we take finitely many charts along the orbit and a periodic
partition of unity `λ_s` in the time variable, and translate successively in the chart
`s` by `λ_s(t)` times the chart expression of `frame t v`.  The vertical derivative at
`v = 0` is `(∑ λ_s(t)) • frame t = frame t`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.ExpChart

open ImplicitAtlas.Full.AN Set Filter
open ImplicitAtlas.Full.EL (OrbitFrame)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open scoped ContDiff Manifold Topology RealInnerProductSpace NNReal

/-- A finite smooth periodic partition of unity in time, subordinate to a family of open
sets containing the corresponding points of a continuous periodic curve. -/
theorem exists_periodic_partition {M : Type} [TopologicalSpace M] (γ : ℝ → M)
    (hγ : Continuous γ) (hper : Function.Periodic γ 1) (U : ℝ → Set M)
    (hU : ∀ s, IsOpen (U s)) (hmem : ∀ s, γ s ∈ U s) :
    ∃ (l : List ℝ) (lam : ℝ → ℝ → ℝ), (∀ s, ContDiff ℝ ∞ (lam s)) ∧
      (∀ s, Function.Periodic (lam s) 1) ∧ (∀ s, ∀ t ∈ tsupport (lam s), γ t ∈ U s) ∧
      ∀ t, (l.map fun s => lam s t).sum = 1 := by
  have hbump : ∀ s : ℝ, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Function.Periodic β 1 ∧ β s = 1 ∧
      (∀ t, 0 ≤ β t) ∧ ∀ t ∈ tsupport β, γ t ∈ U s := by
    intro s
    let c : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * (t - s))
    have hcd : ContDiff ℝ ∞ c :=
      Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hc : Continuous c := hcd.continuous
    have hcper : ∀ (t : ℝ) (n : ℤ), c (t - n) = c t := by
      intro t n
      simp only [c]
      rw [show 2 * Real.pi * (t - n - s) = 2 * Real.pi * (t - s) - n * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi]
    let K : Set ℝ := Icc (s - 1 / 2) (s + 1 / 2) ∩ (γ ⁻¹' U s)ᶜ
    have hK : IsCompact K :=
      isCompact_Icc.inter_right ((hU s).preimage hγ).isClosed_compl
    have hlt : ∀ t ∈ K, c t < 1 := by
      intro t ht
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ht.2 ?_
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h
      have hn' : (n : ℝ) = t - s := by
        have hp : (0:ℝ) < 2 * Real.pi := by positivity
        exact mul_right_cancel₀ hp.ne' (hn.trans (mul_comm _ _))
      have h1 := ht.1.1
      have h2 := ht.1.2
      have hn0 : n = 0 := by
        have h3 : (-1 : ℝ) < n := by linarith
        have h4 : (n : ℝ) < 1 := by linarith
        have h5 : (-1 : ℤ) < n := by exact_mod_cast h3
        have h6 : n < 1 := by exact_mod_cast h4
        omega
      have hts : t = s := by
        rw [hn0, Int.cast_zero] at hn'
        linarith
      show γ t ∈ U s
      rw [hts]
      exact hmem s
    obtain ⟨a, ha1, ha⟩ : ∃ a < 1, ∀ t ∈ K, c t ≤ a := by
      rcases K.eq_empty_or_nonempty with h | h
      · exact ⟨0, one_pos, by simp [h]⟩
      · obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn h hc.continuousOn
        exact ⟨c t, hlt t ht, fun x hx => hmax hx⟩
    have hsupp : ∀ t, a < c t → γ t ∈ U s := by
      intro t ht
      by_contra h
      have habs := abs_le.mp (abs_sub_round (t - s))
      have hmemK : t - (round (t - s) : ℤ) ∈ K := by
        refine ⟨⟨by linarith [habs.1], by linarith [habs.2]⟩, ?_⟩
        show γ (t - (round (t - s) : ℤ)) ∉ U s
        have : γ (t - (round (t - s) : ℤ)) = γ t := by
          simpa using hper.sub_int_mul_eq (round (t - s)) (x := t)
        rwa [this]
      have := ha _ hmemK
      rw [hcper] at this
      linarith
    let m : ℝ := (a + 1) / 2
    have hm : 0 < 1 - m := by simp only [m]; linarith
    refine ⟨fun t => Real.smoothTransition ((c t - m) / (1 - m)), ?_, ?_, ?_, ?_, ?_⟩
    · exact Real.smoothTransition.contDiff.comp ((hcd.sub contDiff_const).div_const _)
    · intro t
      have : c (t + 1) = c t := by
        simp only [c]
        rw [show 2 * Real.pi * (t + 1 - s) = 2 * Real.pi * (t - s) + 2 * Real.pi by ring,
          Real.cos_add_two_pi]
      change Real.smoothTransition ((c (t + 1) - m) / (1 - m))
        = Real.smoothTransition ((c t - m) / (1 - m))
      rw [this]
    · have : c s = 1 := by simp [c]
      show Real.smoothTransition ((c s - m) / (1 - m)) = 1
      rw [this, div_self hm.ne']
      exact Real.smoothTransition.one_of_one_le le_rfl
    · exact fun t => Real.smoothTransition.nonneg _
    · intro t ht
      have hcl : tsupport (fun t => Real.smoothTransition ((c t - m) / (1 - m)))
          ⊆ {t | m ≤ c t} := by
        refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const hc)
        by_contra h
        refine hx (Real.smoothTransition.zero_of_nonpos ?_)
        exact div_nonpos_of_nonpos_of_nonneg (by
          have : c x < m := lt_of_not_ge h
          linarith) hm.le
      have h1 : m ≤ c t := hcl ht
      refine hsupp t (lt_of_lt_of_le ?_ h1)
      simp only [m]
      linarith
  choose β hβ hβper hβ1 hβ0 hβs using hbump
  have hO : ∀ s, IsOpen {t | 0 < β s t} :=
    fun s => isOpen_lt continuous_const (hβ s).continuous
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_finite_subcover
    (fun s => {t | 0 < β s t}) hO (fun t _ => mem_iUnion.2 ⟨t, by
      show 0 < β t t
      rw [hβ1]
      exact one_pos⟩)
  let B : ℝ → ℝ := fun t => ∑ s ∈ S, β s t
  have hB : ∀ t, 0 < B t := by
    intro t
    have := hS ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    simp only [mem_iUnion, mem_setOf_eq] at this
    obtain ⟨s, hs, hpos⟩ := this
    have hfr : β s (Int.fract t) = β s t := by
      have h := (hβper s).sub_int_mul_eq ⌊t⌋ (x := t)
      rw [mul_one] at h
      exact h
    rw [hfr] at hpos
    exact Finset.sum_pos' (fun s _ => hβ0 s t) ⟨s, hs, hpos⟩
  have hBd : ContDiff ℝ ∞ B := ContDiff.sum fun s _ => hβ s
  refine ⟨S.toList, fun s t => β s t / B t, fun s => (hβ s).div hBd (fun t => (hB t).ne'),
    ?_, ?_, ?_⟩
  · intro s t
    have h1 : B (t + 1) = B t := Finset.sum_congr rfl fun x _ => hβper x t
    simp only [hβper s t, h1]
  · intro s t ht
    refine hβs s t (closure_mono (fun x hx => ?_) ht)
    intro h0
    exact hx (by simp only [h0, zero_div])
  · intro t
    have hlist : (S.toList.map fun s => β s t / B t).sum = ∑ s ∈ S, β s t / B t := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    rw [hlist, ← Finset.sum_div]
    exact div_self (hB t).ne'

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M}
  {H : ℝ → M → ℝ} {γ : ℝ → M} (G : OrbitFrame σ J H γ V)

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

theorem expChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type}
    [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (_hb : ∀ t, Function.Bijective (G.transport t)) :
    ∃ e ρ, G.IsExpChart e ρ := by
  haveI : I.Boundaryless := ⟨hI⟩
  letI := σ.manifold
  haveI : FiniteDimensional ℝ E := σ.finite
  obtain ⟨l, lam, hlam, hper, hsupp, hsum⟩ := exists_periodic_partition γ
    (contMDiff_orbit G).continuous G.periodic (fun s => (extChartAt I (γ s)).source)
    (fun s => isOpen_extChartAt_source _) (fun s => mem_extChartAt_source _)
  set e : ℝ → V → M := path G lam l with he
  have hper_e : Function.Periodic e 1 := fun t => funext fun v =>
    path_periodic G lam hper l t v
  have h0 : ∀ t, e t 0 = γ t := fun t => path_zero G lam hsupp l t
  have hderiv : ∀ t, HasMFDerivAt 𝓘(ℝ, V) I (e t) 0 (frameE G t : V →L[ℝ] E) := by
    intro t
    have := path_deriv G lam hsupp l t
    rwa [hsum t, one_smul] at this
  let Q : ℝ → ℝ → Prop := fun r t =>
    (∀ v : V, ‖v‖ < r → ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) (t, v))
      ∧ Set.InjOn (e t) (Metric.ball 0 r)
  have hQmono : ∀ r r' t, r' ≤ r → Q r t → Q r' t := fun r r' t hr h =>
    ⟨fun v hv => h.1 v (lt_of_lt_of_le hv hr), h.2.mono (Metric.ball_subset_ball hr)⟩
  have hloc : ∀ t0 : ℝ, ∃ r > 0, ∀ᶠ t in 𝓝 t0, Q r t := by
    intro t0
    have hsm : ∀ᶠ p in 𝓝 (t0, (0 : V)),
        ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) p :=
      path_smooth G lam hlam hsupp l t0
    set φ := extChartAt I (γ t0) with hφ
    set f : ℝ × V → E := fun p => φ (e p.1 p.2) with hf
    have hsrc : γ t0 ∈ φ.source := mem_extChartAt_source _
    have hchart : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (e t0 0) := by
      rw [h0]
      exact contMDiffAt_extChartAt
    have hfm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞ f (t0, 0) :=
      ContMDiffAt.comp (t0, (0 : V)) (g := φ) (f := Function.uncurry e) hchart hsm.self_of_nhds
    have hfd : ContDiffAt ℝ ∞ f (t0, 0) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hfm
      exact hfm.contDiffAt
    have hst := hfd.hasStrictFDerivAt (by norm_num)
    set L := fderiv ℝ f (t0, 0) with hL
    set A : V →L[ℝ] E := L.comp (ContinuousLinearMap.inr ℝ ℝ V) with hA
    set D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ (γ t0) with hD
    have hA1 : HasFDerivAt (fun v : V => f (t0, v)) A 0 := by
      have hin : HasFDerivAt (fun v : V => (t0, v)) (ContinuousLinearMap.inr ℝ ℝ V) 0 :=
        hasFDerivAt_prod_mk_right t0 (0 : V)
      exact hst.hasFDerivAt.comp (0 : V) hin
    have hA2 : HasFDerivAt (fun v : V => f (t0, v)) (D.comp (frameE G t0 : V →L[ℝ] E)) 0 := by
      have hφd : HasMFDerivAt I 𝓘(ℝ, E) φ (e t0 0) D := by
        rw [h0]
        exact (mdifferentiableAt_chart (γ t0) hsrc).hasMFDerivAt
      exact hasMFDerivAt_iff_hasFDerivAt.1 (hφd.comp (0 : V) (hderiv t0))
    have hAeq : A = D.comp (frameE G t0 : V →L[ℝ] E) := hA1.unique hA2
    have hAinj : LinearMap.ker (A : V →ₗ[ℝ] E) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have hz : φ (γ t0) ∈ φ.target := φ.map_source hsrc
      have key : ∀ (q : M), q = γ t0 → ∀ X : E,
          (mfderiv I 𝓘(ℝ, E) φ q X : E) = D X := by
        rintro q rfl X
        rfl
      have h1 := dsymm_dchart (γ t0) hz ((frameE G t0 : V →L[ℝ] E) v)
      rw [key _ (φ.left_inv hsrc)] at h1
      have h2 : D ((frameE G t0 : V →L[ℝ] E) v) = 0 := by
        have : A v = 0 := hv
        rw [hAeq] at this
        exact this
      rw [h2] at h1
      have h3 : (frameE G t0 : V →L[ℝ] E) v = 0 := by
        rw [← h1]
        exact map_zero _
      exact (frameE G t0).injective (h3.trans (map_zero (frameE G t0)).symm)
    obtain ⟨K, hK, hanti⟩ := (A : V →ₗ[ℝ] E).exists_antilipschitzWith hAinj
    have hcpos : (0 : ℝ≥0) < (2 * K)⁻¹ := by positivity
    obtain ⟨S, hS, happ⟩ := hst.approximates_deriv_on_nhds (c := (2 * K)⁻¹) (Or.inr hcpos)
    obtain ⟨r1, hr1, hS1⟩ := Metric.mem_nhds_iff.1 hS
    obtain ⟨r2, hr2, hS2⟩ := Metric.eventually_nhds_iff_ball.1 hsm
    set r := min r1 r2 with hr
    have hr0 : 0 < r := lt_min hr1 hr2
    refine ⟨r, hr0, ?_⟩
    filter_upwards [Metric.ball_mem_nhds t0 hr0] with t ht
    have hmem : ∀ v : V, ‖v‖ < r → (t, v) ∈ Metric.ball (t0, (0 : V)) r := by
      intro v hv
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ht (by rwa [dist_zero_right])
    refine ⟨fun v hv => hS2 _ (Metric.ball_subset_ball (min_le_right _ _) (hmem v hv)), ?_⟩
    intro v hv w hw hvw
    rw [mem_ball_zero_iff] at hv hw
    have hv' := hS1 (Metric.ball_subset_ball (min_le_left _ _) (hmem v hv))
    have hw' := hS1 (Metric.ball_subset_ball (min_le_left _ _) (hmem w hw))
    have h1 := happ _ hv' _ hw'
    have hfeq : f (t, v) = f (t, w) := congrArg φ hvw
    have hsub : ((t, v) : ℝ × V) - (t, w) = (0, v - w) := by
      rw [Prod.mk_sub_mk, sub_self]
    rw [hfeq, sub_self, zero_sub, norm_neg, hsub] at h1
    have hnorm : ‖((0 : ℝ), v - w)‖ = ‖v - w‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    rw [hnorm] at h1
    have h2 : ‖v - w‖ ≤ K * ‖A (v - w)‖ := by
      have := hanti.le_mul_dist (v - w) 0
      rw [dist_zero_right, map_zero, dist_zero_right] at this
      exact this
    have h3 : ‖A (v - w)‖ ≤ ((2 * K)⁻¹ : ℝ≥0) * ‖v - w‖ := h1
    have h4 : (K : ℝ) * (((2 * K)⁻¹ : ℝ≥0) : ℝ) = 1 / 2 := by
      have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
      push_cast
      rw [mul_inv, ← mul_assoc, mul_comm (K : ℝ), mul_assoc, mul_inv_cancel₀ hK', mul_one,
        one_div]
    have h5 : ‖v - w‖ ≤ 1 / 2 * ‖v - w‖ := by
      calc ‖v - w‖ ≤ K * ‖A (v - w)‖ := h2
        _ ≤ K * (((2 * K)⁻¹ : ℝ≥0) * ‖v - w‖) :=
          mul_le_mul_of_nonneg_left h3 K.coe_nonneg
        _ = 1 / 2 * ‖v - w‖ := by rw [← mul_assoc, h4]
    have h6 : ‖v - w‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h6)
  have hunif : ∃ r > 0, ∀ t ∈ Icc (0:ℝ) 1, Q r t := by
    refine (isCompact_Icc (a := (0:ℝ)) (b := 1)).induction_on
      (p := fun s => ∃ r > 0, ∀ t ∈ s, Q r t) ⟨1, one_pos, fun t ht => ht.elim⟩ ?_ ?_ ?_
    · rintro s s' hss ⟨r, hr, h⟩
      exact ⟨r, hr, fun t ht => h t (hss ht)⟩
    · rintro s s' ⟨r, hr, h⟩ ⟨r', hr', h'⟩
      refine ⟨min r r', lt_min hr hr', fun t ht => ?_⟩
      rcases ht with ht | ht
      · exact hQmono _ _ _ (min_le_left _ _) (h t ht)
      · exact hQmono _ _ _ (min_le_right _ _) (h' t ht)
    · intro t0 _
      obtain ⟨r, hr, h⟩ := hloc t0
      exact ⟨{t | Q r t}, mem_nhdsWithin_of_mem_nhds h, r, hr, fun t ht => ht⟩
  obtain ⟨ρ, hρ, hQ⟩ := hunif
  have hshift : ∀ (t : ℝ), e (t - ⌊t⌋) = e t := by
    intro t
    have h := hper_e.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [mul_one] at h
    exact h
  have hfr : ∀ t, Q ρ (t - ⌊t⌋) := fun t =>
    hQ _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  refine ⟨e, ρ, hρ, hper_e, ?_, fun t => ⟨h0 t, ?_, fun v => ?_⟩⟩
  · rintro ⟨t, v⟩ hv
    have h1 := (hfr t).1 v hv
    have htr : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
        (fun p : ℝ × V => (p.1 - (⌊t⌋ : ℝ), p.2)) (t, v) := by
      have hsub : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - (⌊t⌋ : ℝ)) :=
        (contDiff_id.sub contDiff_const).contMDiff
      have hfst : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞
          (Prod.fst : ℝ × V → ℝ) (t, v) := contMDiffAt_fst
      have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
          (Prod.snd : ℝ × V → V) (t, v) := contMDiffAt_snd
      exact (ContMDiffAt.comp (t, v) (g := fun x : ℝ => x - (⌊t⌋ : ℝ))
        (f := (Prod.fst : ℝ × V → ℝ)) (hsub t) hfst).prod_mk hsnd
    have h2 := ContMDiffAt.comp (t, v) (g := Function.uncurry e)
      (f := fun p : ℝ × V => (p.1 - (⌊t⌋ : ℝ), p.2)) h1 htr
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).contMDiffWithinAt
    have := congrFun (hper_e.sub_int_mul_eq ⌊t⌋ (x := p.1)) p.2
    rw [mul_one] at this
    exact this.symm
  · have := (hfr t).2
    rwa [hshift t] at this
  · refine Bundle.TotalSpace.ext (h0 t) (heq_of_eq ?_)
    rw [(hderiv t).mfderiv]
    rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.ExpChart

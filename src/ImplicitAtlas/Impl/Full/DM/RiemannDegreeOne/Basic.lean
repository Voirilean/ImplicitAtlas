import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree

/-!
# Genus zero from a function with one simple pole

If a compact connected Riemann surface carries a meromorphic function whose only singularity is
a simple pole, then the function extends to a biholomorphism onto the Riemann sphere.

Injectivity: the set of values with two preimages is open (the map is open), and its closure adds
only critical values.  The sphere minus finitely many points is connected and `∞` has a single,
regular preimage, so the set is empty.  Holomorphy of the inverse then follows from the inverse
function theorem away from critical values and Riemann's removable singularity theorem.
-/

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere Filter Set

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne

section Local

variable {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace N]
  [ChartedSpace ℂ N]

/-- A map read in the preferred charts at `q` and `F q`. -/
def localRep (F : M → N) (q : M) : ℂ → ℂ :=
  fun z => chartAt ℂ (F q) (F ((chartAt ℂ q).symm z))

theorem localRep_analyticAt {F : M → N} {q : M} (h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F q) :
    AnalyticAt ℂ (localRep F q) (chartAt ℂ q q) := by
  have h2 : ContDiffAt ℂ ω (localRep F q) (chartAt ℂ q q) := by
    have := (contMDiffAt_iff.1 h).2
    simpa [localRep, extChartAt, Function.comp_def, contDiffWithinAt_univ] using this
  have h3 := (h2.of_le (le_top : (1 : WithTop ℕ∞) ≤ ω)).eventually (by decide)
  exact Complex.analyticAt_iff_eventually_differentiableAt.2
    (h3.mono fun y hy => hy.differentiableAt le_rfl)

theorem contMDiffAt_of_rep {F : M → N} {q : M} (hc : ContinuousAt F q)
    (h : AnalyticAt ℂ (localRep F q) (chartAt ℂ q q)) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F q := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  have := (h.contDiffAt (n := ω)).contDiffWithinAt (s := Set.univ)
  simpa [localRep, extChartAt, Function.comp_def] using this

end Local

theorem sphere_compl_preconnected (K : Set RiemannSphere) (hK : K.Finite) :
    IsPreconnected Kᶜ := by
  have hK' : ((OnePoint.some : ℂ → RiemannSphere) ⁻¹' K).Finite :=
    hK.preimage (OnePoint.coe_injective.injOn)
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have h1 := (hK'.countable.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected
  have h2 := h1.image (OnePoint.some : ℂ → RiemannSphere) OnePoint.continuous_coe.continuousOn
  have hd : Dense ((OnePoint.some : ℂ → RiemannSphere) ''
      ((OnePoint.some : ℂ → RiemannSphere) ⁻¹' K)ᶜ) :=
    OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe (hK'.countable.dense_compl ℝ)
  refine h2.subset_closure ?_ (fun x _ => hd x)
  rintro _ ⟨z, hz, rfl⟩
  exact hz

theorem sphere_open_infinite {A : Set RiemannSphere} (hA : IsOpen A) (hne : A.Nonempty) :
    A.Infinite := by
  obtain ⟨z, hz⟩ := (OnePoint.denseRange_coe (X := ℂ)).exists_mem_open hA hne
  have h := infinite_of_mem_nhds z ((hA.preimage OnePoint.continuous_coe).mem_nhds hz)
  exact (h.image OnePoint.coe_injective.injOn).mono (image_preimage_subset _ _)

theorem chartAt_infty :
    chartAt ℂ (OnePoint.infty : RiemannSphere) = RiemannSphere.chartInf := if_pos rfl

theorem chartAt_coe (z : ℂ) :
    chartAt ℂ (OnePoint.some z : RiemannSphere) = RiemannSphere.chart0 :=
  if_neg (OnePoint.coe_ne_infty z)

theorem chartInf_target : RiemannSphere.chartInf.target = univ := by
  simp [RiemannSphere.chartInf, RiemannSphere.chart0, PartialHomeomorph.trans_target]

theorem sphereOfSimplePole (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (p : M) (f : M → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f {p}ᶜ)
    (hpole : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt ℂ p).source ∧
      ∃ H : M → ℂ, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H V ∧ ∀ y ∈ V, y ≠ p →
        f y = (chartAt ℂ p y - chartAt ℂ p p)⁻¹ + H y) :
    Nonempty (M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere) := by
  classical
  obtain ⟨V, hVo, hpV, _, H, hH, hfH⟩ := hpole
  obtain ⟨e, he⟩ : ∃ e : PartialHomeomorph M ℂ, e = chartAt ℂ p := ⟨_, rfl⟩
  have hpe : p ∈ e.source := he ▸ mem_chart_source ℂ p
  rw [← he] at hfH
  obtain ⟨z₀, hz₀⟩ : ∃ z : ℂ, z = e p := ⟨_, rfl⟩
  have hz₀t : z₀ ∈ e.target := hz₀ ▸ e.map_source hpe
  have hsymm : e.symm z₀ = p := by rw [hz₀]; exact e.left_inv hpe
  let F : M → RiemannSphere := fun x => if x = p then OnePoint.infty else OnePoint.some (f x)
  have Fp : F p = OnePoint.infty := if_pos rfl
  have Fne : ∀ x, x ≠ p → F x = OnePoint.some (f x) := fun x hx => if_neg hx
  have Finf : ∀ x, F x = OnePoint.infty → x = p := fun x hx => by
    by_contra h
    rw [Fne x h] at hx
    exact OnePoint.coe_ne_infty _ hx
  -- the representative near the pole
  let h : ℂ → ℂ := fun z => H (e.symm z)
  have hh : AnalyticAt ℂ h z₀ := by
    have := localRep_analyticAt (F := H) (q := p) (hH.contMDiffAt (hVo.mem_nhds hpV))
    rw [← he, ← hz₀] at this
    have e1 : localRep H p = h := by
      funext z
      simp [localRep, h, he]
    rwa [e1] at this
  let k : ℂ → ℂ := fun z => (z - z₀) / (1 + (z - z₀) * h z)
  have hden : AnalyticAt ℂ (fun z => 1 + (z - z₀) * h z) z₀ :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hh)
  have hden0 : (1 + (z₀ - z₀) * h z₀) ≠ 0 := by simp
  have hk : AnalyticAt ℂ k z₀ := (analyticAt_id.sub analyticAt_const).div hden hden0
  have hk' : HasDerivAt k 1 z₀ := by
    have h1 : HasDerivAt (fun z : ℂ => z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
    have := h1.div hden.differentiableAt.hasDerivAt hden0
    simpa using this
  have hk0 : k z₀ = 0 := by simp [k]
  have near : ∀ᶠ y in 𝓝 p, F y = RiemannSphere.chartInf.symm (k (e y)) := by
    have hcont : ContinuousAt (fun y => 1 + (e y - z₀) * H y) p :=
      continuousAt_const.add (((e.continuousAt hpe).sub continuousAt_const).mul
        (hH.continuousOn.continuousAt (hVo.mem_nhds hpV)))
    have hne : ∀ᶠ y in 𝓝 p, 1 + (e y - z₀) * H y ≠ 0 :=
      hcont.eventually_ne (by simp [hz₀])
    filter_upwards [e.open_source.mem_nhds hpe, hVo.mem_nhds hpV, hne] with y hys hyV hyn
    have hhy : h (e y) = H y := congrArg H (e.left_inv hys)
    rw [chartInf_symm_apply, inv_coe]
    by_cases hy : y = p
    · subst hy
      rw [if_pos (by rw [← hz₀]; exact hk0)]
      exact Fp
    · have hw : e y - z₀ ≠ 0 := by
        rw [sub_ne_zero, hz₀]
        exact fun c => hy (e.injOn hys hpe c)
      have hkne : k (e y) ≠ 0 := by
        simp only [k, hhy]
        exact div_ne_zero hw hyn
      rw [if_neg hkne, Fne y hy]
      congr 1
      simp only [k, hhy, inv_div]
      rw [hfH y hyV hy, ← hz₀]
      field_simp
      try ring
  have hF : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F := by
    intro y
    by_cases hy : y = p
    · rw [hy]
      have hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => k (e y)) p := by
        refine contMDiffAt_of_rep ?_ ?_
        · exact ContinuousAt.comp (g := k) (f := e) (hz₀ ▸ hk.continuousAt) (e.continuousAt hpe)
        · rw [← he, ← hz₀]
          refine hk.congr ?_
          filter_upwards [e.open_target.mem_nhds hz₀t] with z hz
          have : localRep (fun y => k (e y)) p z = k (e (e.symm z)) := by
            simp [localRep, he]
          rw [this, e.right_inv hz]
      have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω RiemannSphere.chartInf.symm (k (e p)) := by
        have := contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (H := ℂ)
          (x := (OnePoint.infty : RiemannSphere))
        rw [chartAt_infty] at this
        exact this.contMDiffAt (by rw [chartInf_target]; exact univ_mem)
      exact (hc.comp p hg).congr_of_eventuallyEq near
    · have hfy : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f y :=
        hf.contMDiffAt (isOpen_compl_singleton.mem_nhds hy)
      have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω RiemannSphere.chart0.symm (f y) := by
        have := contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (H := ℂ)
          (x := (OnePoint.some 0 : RiemannSphere))
        rw [chartAt_coe] at this
        exact this.contMDiffAt univ_mem
      refine (hc.comp y hfy).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
      exact Fne y' hy'
  -- the map is nowhere locally constant
  have other : ∃ q, q ≠ p := by
    obtain ⟨z, hz, hne⟩ :=
      (infinite_of_mem_nhds z₀ (e.open_target.mem_nhds hz₀t)).nontrivial.exists_ne z₀
    refine ⟨e.symm z, fun c => hne ?_⟩
    rw [← e.right_inv hz, c, hz₀]
  have nc : ∀ q, ¬ ∀ᶠ y in 𝓝 q, F y = F q := by
    let S : Set M := {q | ∀ᶠ y in 𝓝 q, F y = F q}
    have Sopen : IsOpen S := isOpen_iff_mem_nhds.2 fun q hq => by
      have hq' : ∀ᶠ y in 𝓝 q, F y = F q := hq
      filter_upwards [eventually_eventually_nhds.2 hq', hq'] with q' h1 h2
      exact h1.mono fun y hy => hy.trans h2.symm
    have Sclosed : IsClosed S := isClosed_of_closure_subset fun q hq => by
      obtain ⟨e1, he1⟩ : ∃ e1 : PartialHomeomorph M ℂ, e1 = chartAt ℂ q := ⟨_, rfl⟩
      have hq1 : q ∈ e1.source := he1 ▸ mem_chart_source ℂ q
      have hφ := localRep_analyticAt (F := F) (q := q) (hF q)
      rw [← he1] at hφ
      have hsrc : ∀ᶠ z in 𝓝 (e1 q), F (e1.symm z) ∈ (chartAt ℂ (F q)).source := by
        have hc : ContinuousAt (fun z => F (e1.symm z)) (e1 q) :=
          ContinuousAt.comp (g := F) hF.continuous.continuousAt
            (e1.continuousAt_symm (e1.map_source hq1))
        refine hc.preimage_mem_nhds ((chartAt ℂ (F q)).open_source.mem_nhds ?_)
        rw [e1.left_inv hq1]
        exact mem_chart_source _ _
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.eventually_analyticAt.and hsrc)
      have hU : e1.source ∩ e1 ⁻¹' Metric.ball (e1 q) r ∈ 𝓝 q :=
        inter_mem (e1.open_source.mem_nhds hq1)
          ((e1.continuousAt hq1).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
      obtain ⟨q', ⟨hq's, hq'b⟩, hq'S⟩ := mem_closure_iff_nhds.1 hq _ hU
      have hconst : ∀ᶠ z in 𝓝 (e1 q'), localRep F q z = localRep F q (e1 q') := by
        have hc : Tendsto e1.symm (𝓝 (e1 q')) (𝓝 q') := by
          have := (e1.continuousAt_symm (e1.map_source hq's)).tendsto
          rwa [e1.left_inv hq's] at this
        have hq'' : ∀ᶠ y in 𝓝 q', F y = F q' := hq'S
        filter_upwards [hc.eventually hq''] with z hz
        simp only [localRep, ← he1, e1.left_inv hq's, hz]
      have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (f := localRep F q) (g := fun _ => localRep F q (e1 q'))
        (U := Metric.ball (e1 q) r) (fun z hz => (hb z hz).1) analyticOnNhd_const
        (convex_ball _ _).isPreconnected hq'b hconst
      have hval : ∀ y ∈ e1.source ∩ e1 ⁻¹' Metric.ball (e1 q) r,
          F y ∈ (chartAt ℂ (F q)).source ∧
            chartAt ℂ (F q) (F y) = localRep F q (e1 q') := by
        rintro y ⟨hys, hyb⟩
        refine ⟨?_, ?_⟩
        · have := (hb (e1 y) hyb).2
          rwa [e1.left_inv hys] at this
        · have := heq hyb
          simpa only [localRep, ← he1, e1.left_inv hys] using this
      have hqU : q ∈ e1.source ∩ e1 ⁻¹' Metric.ball (e1 q) r := ⟨hq1, Metric.mem_ball_self hr⟩
      show ∀ᶠ y in 𝓝 q, F y = F q
      filter_upwards [hU] with y hy
      exact (chartAt ℂ (F q)).injOn (hval y hy).1 (hval q hqU).1
        ((hval y hy).2.trans (hval q hqU).2.symm)
    intro q hq
    have hS : S = univ := IsClopen.eq_univ ⟨Sclosed, Sopen⟩ ⟨q, hq⟩
    have hlc : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq F).2 fun x => by
      have : x ∈ S := hS ▸ mem_univ x
      exact this
    obtain ⟨a, ha⟩ := other
    exact ha (Finf a ((hlc.apply_eq_of_preconnectedSpace a p).trans Fp))
  have rep_nc : ∀ q, ¬ ∀ᶠ z in 𝓝 (chartAt ℂ q q),
      localRep F q z = localRep F q (chartAt ℂ q q) := by
    intro q hc
    apply nc q
    have h1 := ((chartAt ℂ q).continuousAt (mem_chart_source ℂ q)).eventually hc
    have h2 : ∀ᶠ y in 𝓝 q, F y ∈ (chartAt ℂ (F q)).source :=
      hF.continuous.continuousAt.preimage_mem_nhds
        ((chartAt ℂ (F q)).open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [h1, h2, (chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)]
      with y hy hy2 hy3
    apply (chartAt ℂ (F q)).injOn hy2 (mem_chart_source _ _)
    simpa only [localRep, (chartAt ℂ q).left_inv hy3,
      (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] using hy
  have Fopen : IsOpenMap F := isOpenMap_iff_nhds_le.2 fun q => by
    intro s hs
    have hs' : F ⁻¹' s ∈ 𝓝 q := hs
    obtain ⟨e1, he1⟩ : ∃ e1 : PartialHomeomorph M ℂ, e1 = chartAt ℂ q := ⟨_, rfl⟩
    have hq1 : q ∈ e1.source := he1 ▸ mem_chart_source ℂ q
    obtain ⟨e2, he2⟩ : ∃ e2 : PartialHomeomorph RiemannSphere ℂ, e2 = chartAt ℂ (F q) :=
      ⟨_, rfl⟩
    have hq2 : F q ∈ e2.source := he2 ▸ mem_chart_source ℂ (F q)
    have hφ := localRep_analyticAt (F := F) (q := q) (hF q)
    have hn := rep_nc q
    rw [← he1] at hφ hn
    have hopen := hφ.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
    have h2 : F ⁻¹' e2.source ∈ 𝓝 q :=
      hF.continuous.continuousAt.preimage_mem_nhds (e2.open_source.mem_nhds hq2)
    have ht : e1 '' (F ⁻¹' s ∩ F ⁻¹' e2.source ∩ e1.source) ∈ 𝓝 (e1 q) :=
      e1.image_mem_nhds hq1 (inter_mem (inter_mem hs' h2) (e1.open_source.mem_nhds hq1))
    have himg := hopen (image_mem_map (m := localRep F q) ht)
    have hval : localRep F q (e1 q) = e2 (F q) := by
      simp only [localRep, ← he1, ← he2, e1.left_inv hq1]
    rw [hval] at himg
    filter_upwards [(e2.continuousAt hq2).preimage_mem_nhds himg, e2.open_source.mem_nhds hq2]
      with w hw hws
    obtain ⟨z, ⟨y, ⟨⟨hys, hy2⟩, hy1⟩, rfl⟩, hz⟩ := hw
    have : e2 (F y) = e2 w := by simpa only [localRep, ← he1, ← he2, e1.left_inv hy1] using hz
    rw [← e2.injOn hy2 hws this]
    exact hys
  have Fsurj : Function.Surjective F := by
    have : PreconnectedSpace RiemannSphere :=
      ⟨by simpa using sphere_compl_preconnected ∅ finite_empty⟩
    rw [← range_eq_univ]
    exact IsClopen.eq_univ ⟨(isCompact_range hF.continuous).isClosed, Fopen.isOpen_range⟩
      ⟨F p, mem_range_self p⟩
  -- regular points
  have iso : ∀ q0, ∀ᶠ q in 𝓝 q0, q ≠ q0 → q ∈ (chartAt ℂ q0).source ∧
      F q ∈ (chartAt ℂ (F q0)).source ∧ AnalyticAt ℂ (localRep F q0) (chartAt ℂ q0 q) ∧
      deriv (localRep F q0) (chartAt ℂ q0 q) ≠ 0 := by
    intro q0
    have hφ := localRep_analyticAt (F := F) (q := q0) (hF q0)
    have hd : ∀ᶠ z in 𝓝[≠] (chartAt ℂ q0 q0), deriv (localRep F q0) z ≠ 0 := by
      have hdφ : AnalyticAt ℂ (deriv (localRep F q0)) (chartAt ℂ q0 q0) := by
        obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hφ.eventually_analyticAt
        have hb' : AnalyticOnNhd ℂ (localRep F q0) (Metric.ball (chartAt ℂ q0 q0) r) := hb
        exact hb'.deriv _ (Metric.mem_ball_self hr)
      rcases hdφ.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
      · exfalso
        apply rep_nc q0
        obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and hφ.eventually_analyticAt)
        filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
        have := (convex_ball (chartAt ℂ q0 q0) r).norm_image_sub_le_of_norm_deriv_le
          (f := localRep F q0) (C := 0) (fun w hw => (hb w hw).2.differentiableAt)
          (fun w hw => by rw [(hb w hw).1]; simp) (Metric.mem_ball_self hr) hz
        rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
      · exact h0
    have hc := (chartAt ℂ q0).continuousAt (mem_chart_source ℂ q0)
    filter_upwards [hc.eventually (eventually_nhdsWithin_iff.1 hd),
      hc.eventually hφ.eventually_analyticAt,
      (chartAt ℂ q0).open_source.mem_nhds (mem_chart_source ℂ q0),
      hF.continuous.continuousAt.preimage_mem_nhds
        ((chartAt ℂ (F q0)).open_source.mem_nhds (mem_chart_source _ _))] with q h1 h2 h3 h4 hq
    exact ⟨h3, h4, h2, h1 (fun c => hq ((chartAt ℂ q0).injOn h3 (mem_chart_source _ _) c))⟩
  have loc_inj : ∀ q0 q, q ∈ (chartAt ℂ q0).source → F q ∈ (chartAt ℂ (F q0)).source →
      AnalyticAt ℂ (localRep F q0) (chartAt ℂ q0 q) →
      deriv (localRep F q0) (chartAt ℂ q0 q) ≠ 0 → ∃ U ∈ 𝓝 q, InjOn F U := by
    intro q0 q h1 h2 han hd
    have hs := ((han.contDiffAt (n := 1)).hasStrictDerivAt le_rfl).hasStrictFDerivAt_equiv hd
    have hl := hs.eventually_left_inverse
    refine ⟨{y | y ∈ (chartAt ℂ q0).source ∧ F y ∈ (chartAt ℂ (F q0)).source ∧
      hs.localInverse (localRep F q0) _ _ (localRep F q0 (chartAt ℂ q0 y)) =
        chartAt ℂ q0 y}, ?_, ?_⟩
    · filter_upwards [(chartAt ℂ q0).open_source.mem_nhds h1,
        hF.continuous.continuousAt.preimage_mem_nhds
          ((chartAt ℂ (F q0)).open_source.mem_nhds h2),
        ((chartAt ℂ q0).continuousAt h1).eventually hl] with y a b c
      exact ⟨a, b, c⟩
    · rintro a ⟨a1, _, a3⟩ b ⟨b1, _, b3⟩ hab
      have : localRep F q0 (chartAt ℂ q0 a) = localRep F q0 (chartAt ℂ q0 b) := by
        simp only [localRep, (chartAt ℂ q0).left_inv a1, (chartAt ℂ q0).left_inv b1, hab]
      rw [this] at a3
      exact (chartAt ℂ q0).injOn a1 b1 (a3.symm.trans b3)
  have pinj : ∃ U ∈ 𝓝 p, InjOn F U := by
    have hφ := localRep_analyticAt (F := F) (q := p) (hF p)
    refine loc_inj p p (mem_chart_source _ _) (mem_chart_source _ _) hφ ?_
    have heq : localRep F p =ᶠ[𝓝 z₀] k := by
      have hc : Tendsto e.symm (𝓝 z₀) (𝓝 p) := by
        have := (e.continuousAt_symm hz₀t).tendsto
        rwa [hsymm] at this
      filter_upwards [hc.eventually near, e.open_target.mem_nhds hz₀t] with z h1 h2
      simp only [localRep, Fp, chartAt_infty, ← he, h1, e.right_inv h2]
      exact RiemannSphere.chartInf.right_inv (by rw [chartInf_target]; trivial)
    rw [← he, ← hz₀, heq.deriv_eq, hk'.deriv]
    exact one_ne_zero
  let Crit : Set M := {q | ∀ U ∈ 𝓝 q, ¬ InjOn F U}
  have Cfin : Crit.Finite := by
    have : ∀ q0 ∈ (univ : Set M), {q | q ≠ q0 → q ∉ Crit} ∈ 𝓝 q0 := fun q0 _ => by
      filter_upwards [iso q0] with q hq hne hc
      obtain ⟨a, b, c, d⟩ := hq hne
      obtain ⟨U, hU, hinj⟩ := loc_inj q0 q a b c d
      exact hc U hU hinj
    obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover _ this
    refine t.finite_toSet.subset fun q hq => ?_
    obtain ⟨q0, hq0, hh0⟩ := mem_iUnion₂.1 (ht (mem_univ q))
    by_contra hqt
    exact hh0 (fun c => hqt (c ▸ hq0)) hq
  -- injectivity
  let A : Set RiemannSphere := {w | ∃ x y, x ≠ y ∧ F x = w ∧ F y = w}
  have Aopen : IsOpen A := isOpen_iff_mem_nhds.2 fun w hw => by
    obtain ⟨x, y, hxy, hx, hy⟩ := hw
    obtain ⟨U, W, hU, hW, hxU, hyW, hd⟩ := t2_separation hxy
    have h1 := (Fopen U hU).mem_nhds (mem_image_of_mem F hxU)
    have h2 := (Fopen W hW).mem_nhds (mem_image_of_mem F hyW)
    rw [hx] at h1
    rw [hy] at h2
    filter_upwards [h1, h2] with w' ha hb
    obtain ⟨a, ha, ea⟩ := ha
    obtain ⟨b, hb, eb⟩ := hb
    exact ⟨a, b, fun c => Set.disjoint_left.1 hd ha (c ▸ hb), ea, eb⟩
  have Ainf : OnePoint.infty ∉ A := by
    rintro ⟨x, y, hxy, hx, hy⟩
    exact hxy ((Finf x hx).trans (Finf y hy).symm)
  have Acl : closure A ⊆ A ∪ F '' Crit := by
    let P : Set (M × M) := {z | z.1 ≠ z.2 ∧ F z.1 = F z.2}
    have hcl : closure A ⊆ (fun z : M × M => F z.1) '' closure P := by
      refine closure_minimal ?_
        (isClosed_closure.isCompact.image (hF.continuous.comp continuous_fst)).isClosed
      rintro w ⟨x, y, hxy, hx, hy⟩
      exact ⟨(x, y), subset_closure ⟨hxy, hx.trans hy.symm⟩, hx⟩
    intro w hw
    obtain ⟨⟨x, y⟩, hz, rfl⟩ := hcl hw
    have heq : F x = F y :=
      closure_minimal (s := P) (t := {z : M × M | F z.1 = F z.2}) (fun z hz => hz.2)
        (isClosed_eq (hF.continuous.comp continuous_fst) (hF.continuous.comp continuous_snd)) hz
    by_cases hxy : x = y
    · right
      subst hxy
      refine ⟨x, fun U hU hinj => ?_, rfl⟩
      obtain ⟨⟨a, b⟩, hab, hP⟩ := mem_closure_iff_nhds.1 hz (U ×ˢ U) (prod_mem_nhds hU hU)
      exact hP.1 (hinj hab.1 hab.2 hP.2)
    · left
      exact ⟨x, y, hxy, rfl, heq.symm⟩
  have Aempty : A = ∅ := by
    have hK : (F '' Crit).Finite := Cfin.image F
    have hinfK : OnePoint.infty ∈ (F '' Crit)ᶜ := by
      rintro ⟨q, hq, hqi⟩
      rw [Finf q hqi] at hq
      obtain ⟨U, hU, hinj⟩ := pinj
      exact hq U hU hinj
    have hsub : A ⊆ F '' Crit := by
      intro w hw
      by_contra hwK
      have := (sphere_compl_preconnected _ hK).subset_of_closure_inter_subset Aopen
        ⟨w, hwK, hw⟩ (fun u hu => (Acl hu.1).resolve_right hu.2)
      exact Ainf (this hinfK)
    by_contra hne
    exact sphere_open_infinite Aopen (nonempty_iff_ne_empty.2 hne) (hK.subset hsub)
  have Finj : Function.Injective F := fun x y hxy => by
    by_contra hne
    have : F x ∈ A := ⟨x, y, hne, rfl, hxy.symm⟩
    rw [Aempty] at this
    exact this
  -- holomorphy of the inverse
  let G : M ≃ RiemannSphere := Equiv.ofBijective F ⟨Finj, Fsurj⟩
  have hGc : Continuous G.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := G) hF.continuous).symm.continuous
  have hGF : ∀ w, F (G.symm w) = w := fun w => G.apply_symm_apply w
  have hFG : ∀ q, G.symm (F q) = q := fun q => G.symm_apply_apply q
  have hG : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω G.symm := by
    intro w0
    obtain ⟨q0, rfl⟩ := Fsurj w0
    refine contMDiffAt_of_rep hGc.continuousAt ?_
    obtain ⟨e1, he1⟩ : ∃ e1 : PartialHomeomorph M ℂ, e1 = chartAt ℂ q0 := ⟨_, rfl⟩
    have hq1 : q0 ∈ e1.source := he1 ▸ mem_chart_source ℂ q0
    obtain ⟨e2, he2⟩ : ∃ e2 : PartialHomeomorph RiemannSphere ℂ, e2 = chartAt ℂ (F q0) :=
      ⟨_, rfl⟩
    have hq2 : F q0 ∈ e2.source := he2 ▸ mem_chart_source ℂ (F q0)
    have hψ : localRep G.symm (F q0) = fun z => e1 (G.symm (e2.symm z)) := by
      funext z
      simp only [localRep, hFG, ← he1, ← he2]
    rw [hψ, ← he2]
    have hback : G.symm (e2.symm (e2 (F q0))) = q0 := by rw [e2.left_inv hq2, hFG]
    have htend : Tendsto (fun z => G.symm (e2.symm z)) (𝓝 (e2 (F q0))) (𝓝 q0) := by
      have hc : ContinuousAt (fun z => G.symm (e2.symm z)) (e2 (F q0)) :=
        ContinuousAt.comp (g := G.symm) hGc.continuousAt
          (e2.continuousAt_symm (e2.map_source hq2))
      have := hc.tendsto
      rwa [hback] at this
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · rw [eventually_nhdsWithin_iff]
      have htar : ∀ᶠ z in 𝓝 (e2 (F q0)), z ∈ e2.target :=
        e2.open_target.mem_nhds (e2.map_source hq2)
      have hsrc : ∀ᶠ z in 𝓝 (e2 (F q0)), G.symm (e2.symm z) ∈ e1.source :=
        htend.eventually (e1.open_source.mem_nhds hq1)
      filter_upwards [htend.eventually (iso q0), htar.eventually_nhds, hsrc.eventually_nhds]
        with z h1 h2 h3 hz
      have ht := h2.self_of_nhds
      have hs := h3.self_of_nhds
      have hq : G.symm (e2.symm z) ≠ q0 := by
        intro c
        apply hz
        have : e2.symm z = F q0 := by
          have := congrArg F c
          rwa [hGF] at this
        show z = e2 (F q0)
        rw [← this, e2.right_inv ht]
      obtain ⟨_, _, han, hd⟩ := h1 hq
      rw [← he1] at han hd
      refine (HasDerivAt.of_local_left_inverse (f := localRep F q0)
        (g := fun z => e1 (G.symm (e2.symm z))) ?_ han.differentiableAt.hasDerivAt hd
        ?_).differentiableAt
      · exact ContinuousAt.comp (g := e1) (e1.continuousAt hs)
          (ContinuousAt.comp (g := G.symm) hGc.continuousAt (e2.continuousAt_symm ht))
      · filter_upwards [h2, h3] with z' a b
        simp only [localRep, ← he1, ← he2, e1.left_inv b, hGF]
        exact e2.right_inv a
    · exact ContinuousAt.comp (g := e1) (e1.continuousAt (by rw [hback]; exact hq1))
        (ContinuousAt.comp (g := G.symm) hGc.continuousAt
          (e2.continuousAt_symm (e2.map_source hq2)))
  exact ⟨{ toEquiv := G, contMDiff_toFun := hF, contMDiff_invFun := hG }⟩

end ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne

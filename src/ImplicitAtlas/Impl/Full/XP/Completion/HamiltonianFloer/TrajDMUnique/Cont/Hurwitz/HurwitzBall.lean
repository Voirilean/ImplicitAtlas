import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic

/-!
# Maximum-modulus Hurwitz lemma and component-wise holomorphic lemmas

Elementary complex analysis building blocks for `HurwitzUniqueMedianStep`:

1. `hurwitz_exists_zero`: if `h` is continuous on `closedBall 0 ρ` with `h 0 = 0` and no zeros on
   `sphere 0 ρ`, and holomorphic functions `h_seq k` converge uniformly to `h` on `closedBall 0 ρ`,
   then eventually `h_seq k` has a zero in `ball 0 ρ`. Proved via the Maximum Modulus Principle
   applied to `(h_seq k)⁻¹`.
2. Component-wise identity theorem, open mapping theorem, and surjectivity for holomorphic maps
   `g : N → AN.RiemannSphere` from a compact 1D complex manifold `N`.
3. Subsingleton lemma for finite connected images in a `T1Space`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Hurwitz

/-- **Hurwitz zero-existence lemma** on a disc via the Maximum Modulus Principle:
if `h` is continuous on `closedBall 0 ρ` (`ρ > 0`), vanishes at `0`, is nowhere zero on
`sphere 0 ρ`, and `h_seq k` are `DiffContOnCl ℂ · (ball 0 ρ)` converging uniformly to `h`
on `closedBall 0 ρ`, then eventually `h_seq k` has a zero in `ball 0 ρ`. -/
theorem hurwitz_exists_zero {ρ : ℝ} (hρ : 0 < ρ) {h : ℂ → ℂ} {h_seq : ℕ → ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedBall (0 : ℂ) ρ))
    (hh0 : h 0 = 0)
    (hh_sph : ∀ z ∈ sphere (0 : ℂ) ρ, h z ≠ 0)
    (hseq_hol : ∀ᶠ k in atTop, DiffContOnCl ℂ (h_seq k) (ball (0 : ℂ) ρ))
    (h_unif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖h_seq k z - h z‖ < ε) :
    ∀ᶠ k in atTop, ∃ z ∈ ball (0 : ℂ) ρ, h_seq k z = 0 := by
  have hsph_ne : (sphere (0 : ℂ) ρ).Nonempty := ⟨(ρ : ℂ), by simp [abs_of_pos hρ]⟩
  have hsph_comp : IsCompact (sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
  have hnorm_cont : ContinuousOn (fun z => ‖h z‖) (sphere (0 : ℂ) ρ) :=
    continuous_norm.comp_continuousOn (hh_cont.mono sphere_subset_closedBall)
  obtain ⟨z_min, hz_min, hmin⟩ := hsph_comp.exists_isMinOn hsph_ne hnorm_cont
  set m : ℝ := ‖h z_min‖
  have hm : 0 < m := norm_pos_iff.2 (hh_sph z_min hz_min)
  have hm2 : 0 < m / 2 := half_pos hm
  filter_upwards [hseq_hol, h_unif (m / 2) hm2] with k hhol hunif
  by_contra hno
  push_neg at hno
  have hne_sph : ∀ z ∈ sphere (0 : ℂ) ρ, m / 2 < ‖h_seq k z‖ := by
    intro z hz
    have h1 : m ≤ ‖h z‖ := hmin hz
    have h2 : ‖h_seq k z - h z‖ < m / 2 := hunif z (sphere_subset_closedBall hz)
    have h3 : ‖h z‖ - ‖h_seq k z‖ ≤ ‖h_seq k z - h z‖ := by
      have := norm_sub_norm_le (h z) (h_seq k z)
      rwa [norm_sub_rev] at this
    linarith
  have hne_cl : ∀ z ∈ closure (ball (0 : ℂ) ρ), h_seq k z ≠ 0 := by
    intro z hz
    rw [closure_ball (0 : ℂ) hρ.ne'] at hz
    rcases (mem_closedBall_iff_norm.1 hz).lt_or_eq with hlt | heq
    · exact hno z (mem_ball_iff_norm.2 hlt)
    · have hz_sph : z ∈ sphere (0 : ℂ) ρ := mem_sphere_iff_norm.2 heq
      exact norm_pos_iff.1 (lt_trans hm2 (hne_sph z hz_sph))
  have hinv_hol : DiffContOnCl ℂ (fun z => (h_seq k z)⁻¹) (ball (0 : ℂ) ρ) :=
    hhol.inv hne_cl
  have hbd : ∀ z ∈ frontier (ball (0 : ℂ) ρ), ‖(h_seq k z)⁻¹‖ ≤ (m / 2)⁻¹ := by
    intro z hz
    rw [frontier_ball (0 : ℂ) hρ.ne'] at hz
    rw [norm_inv]
    exact inv_anti₀ hm2 (hne_sph z hz).le
  have h0_cl : (0 : ℂ) ∈ closure (ball (0 : ℂ) ρ) := subset_closure (mem_ball_self hρ)
  have hmax : ‖(h_seq k 0)⁻¹‖ ≤ (m / 2)⁻¹ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv_hol hbd h0_cl
  have h0_pos : 0 < ‖h_seq k 0‖ := norm_pos_iff.2 (hne_cl 0 h0_cl)
  have h0_ge : m / 2 ≤ ‖h_seq k 0‖ := by
    rw [norm_inv] at hmax
    exact (inv_le_inv₀ h0_pos hm2).1 hmax
  have h0_lt : ‖h_seq k 0‖ < m / 2 := by
    have := hunif 0 (mem_closedBall_self hρ.le)
    simpa [hh0] using this
  linarith

section ComponentHolomorphic

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]

/-- The set of points in a connected component `K` of `N`. -/
def compSet (K : ConnectedComponents N) : Set N :=
  {x | ConnectedComponents.mk x = K}

omit [T2Space N] [CompactSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] in
lemma compSet_eq_connectedComponent (x : N) :
    compSet (ConnectedComponents.mk x) = connectedComponent x := by
  ext y
  simp only [compSet, mem_setOf_eq]
  constructor
  · intro h
    have : connectedComponent y = connectedComponent x := Quotient.exact h
    exact this ▸ mem_connectedComponent
  · intro hy
    exact Quotient.sound (connectedComponent_eq hy).symm

lemma isOpen_compSet (K : ConnectedComponents N) : IsOpen (compSet K) := by
  refine Quotient.inductionOn K fun x => ?_
  change IsOpen (compSet (ConnectedComponents.mk x))
  rw [compSet_eq_connectedComponent, isOpen_iff_mem_nhds]
  intro y hy
  let e := chartAt ℂ y
  have hys : y ∈ e.source := mem_chart_source ℂ y
  have hyt : e y ∈ e.target := e.map_source hys
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 e.open_target (e y) hyt
  have hU_open : IsOpen (e.source ∩ e ⁻¹' ball (e y) r) :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_ball
  have hyU : y ∈ e.source ∩ e ⁻¹' ball (e y) r := ⟨hys, mem_ball_self hr⟩
  have hU_sub : e.source ∩ e ⁻¹' ball (e y) r ⊆ connectedComponent x := by
    have hpre : IsPreconnected (e.symm '' ball (e y) r) :=
      (convex_ball (e y) r).isPreconnected.image e.symm (e.continuousOn_invFun.mono hbr)
    have hsub_y : e.symm '' ball (e y) r ⊆ connectedComponent y :=
      hpre.subset_connectedComponent ⟨e y, mem_ball_self hr, e.left_inv hys⟩
    intro z ⟨hzs, hzb⟩
    have hz_in : z ∈ e.symm '' ball (e y) r := ⟨e z, hzb, e.left_inv hzs⟩
    have hcc : connectedComponent y = connectedComponent x := (connectedComponent_eq hy).symm
    exact hcc ▸ hsub_y hz_in
  exact Filter.mem_of_superset (hU_open.mem_nhds hyU) hU_sub

lemma isClosed_compSet (K : ConnectedComponents N) : IsClosed (compSet K) := by
  refine Quotient.inductionOn K fun x => ?_
  change IsClosed (compSet (ConnectedComponents.mk x))
  rw [compSet_eq_connectedComponent]
  exact isClosed_connectedComponent

lemma isCompact_compSet (K : ConnectedComponents N) : IsCompact (compSet K) :=
  (isClosed_compSet K).isCompact

lemma isPreconnected_compSet (K : ConnectedComponents N) : IsPreconnected (compSet K) := by
  refine Quotient.inductionOn K fun x => ?_
  change IsPreconnected (compSet (ConnectedComponents.mk x))
  rw [compSet_eq_connectedComponent]
  exact isPreconnected_connectedComponent

omit [T2Space N] [CompactSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] in
lemma nonempty_compSet (K : ConnectedComponents N) : (compSet K).Nonempty := by
  refine Quotient.inductionOn K fun x => ?_
  exact ⟨x, rfl⟩

lemma infinite_compSet (K : ConnectedComponents N) : (compSet K).Infinite := by
  obtain ⟨y, hy⟩ := nonempty_compSet K
  let e := chartAt ℂ y
  have hys : y ∈ e.source := mem_chart_source ℂ y
  have hmem : e.source ∩ compSet K ∈ 𝓝 y :=
    inter_mem (e.open_source.mem_nhds hys) ((isOpen_compSet K).mem_nhds hy)
  have himg : e '' (e.source ∩ compSet K) ∈ 𝓝 (e y) := e.image_mem_nhds hys hmem
  have hinf : (e '' (e.source ∩ compSet K)).Infinite := infinite_of_mem_nhds (e y) himg
  exact hinf.of_image e |>.mono inter_subset_right

/-- A map `g : N → AN.RiemannSphere` is constant on connected component `K`. -/
def IsConstOn (g : N → AN.RiemannSphere) (K : ConnectedComponents N) : Prop :=
  ∀ x y : N, ConnectedComponents.mk x = K → ConnectedComponents.mk y = K → g x = g y

/-- Identity theorem on a connected component of `N`: if a holomorphic map `g : N → RiemannSphere`
is not constant on `K`, then it is nowhere locally constant on `compSet K`. -/
lemma not_eventually_const_of_not_constOn {g : N → AN.RiemannSphere}
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g) {K : ConnectedComponents N}
    (hnc : ¬ IsConstOn g K) {q : N} (hq : ConnectedComponents.mk q = K) :
    ¬ ∀ᶠ y in 𝓝 q, g y = g q := by
  let S : Set N := {p | ∀ᶠ y in 𝓝 p, g y = g p}
  have Sopen : IsOpen S := isOpen_iff_mem_nhds.2 fun p hp => by
    have hp' : ∀ᶠ y in 𝓝 p, g y = g p := hp
    filter_upwards [eventually_eventually_nhds.2 hp', hp'] with p' h1 h2
    exact h1.mono fun y hy => hy.trans h2.symm
  have Sclosed : IsClosed S := isClosed_of_closure_subset fun p hp => by
    obtain ⟨e1, he1⟩ : ∃ e1 : PartialHomeomorph N ℂ, e1 = chartAt ℂ p := ⟨_, rfl⟩
    have hp1 : p ∈ e1.source := he1 ▸ mem_chart_source ℂ p
    have hφ := localRep_analyticAt (F := g) (q := p) (hg p)
    rw [← he1] at hφ
    have hsrc : ∀ᶠ z in 𝓝 (e1 p), g (e1.symm z) ∈ (chartAt ℂ (g p)).source := by
      have hc : ContinuousAt (fun z => g (e1.symm z)) (e1 p) :=
        ContinuousAt.comp (g := g) hg.continuous.continuousAt
          (e1.continuousAt_symm (e1.map_source hp1))
      refine hc.preimage_mem_nhds ((chartAt ℂ (g p)).open_source.mem_nhds ?_)
      rw [e1.left_inv hp1]
      exact mem_chart_source _ _
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.eventually_analyticAt.and hsrc)
    have hU : e1.source ∩ e1 ⁻¹' ball (e1 p) r ∈ 𝓝 p :=
      inter_mem (e1.open_source.mem_nhds hp1)
        ((e1.continuousAt hp1).preimage_mem_nhds (ball_mem_nhds _ hr))
    obtain ⟨p', ⟨hp's, hp'b⟩, hp'S⟩ := mem_closure_iff_nhds.1 hp _ hU
    have hconst : ∀ᶠ z in 𝓝 (e1 p'), localRep g p z = localRep g p (e1 p') := by
      have hc : Tendsto e1.symm (𝓝 (e1 p')) (𝓝 p') := by
        have := (e1.continuousAt_symm (e1.map_source hp's)).tendsto
        rwa [e1.left_inv hp's] at this
      have hp'' : ∀ᶠ y in 𝓝 p', g y = g p' := hp'S
      filter_upwards [hc.eventually hp''] with z hz
      simp only [localRep, ← he1, e1.left_inv hp's, hz]
    have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (f := localRep g p) (g := fun _ => localRep g p (e1 p'))
      (U := ball (e1 p) r) (fun z hz => (hb z hz).1) analyticOnNhd_const
      (convex_ball _ _).isPreconnected hp'b hconst
    have hval : ∀ y ∈ e1.source ∩ e1 ⁻¹' ball (e1 p) r,
        g y ∈ (chartAt ℂ (g p)).source ∧
          chartAt ℂ (g p) (g y) = localRep g p (e1 p') := by
      rintro y ⟨hys, hyb⟩
      refine ⟨?_, ?_⟩
      · have := (hb (e1 y) hyb).2
        rwa [e1.left_inv hys] at this
      · have := heq hyb
        simpa only [localRep, ← he1, e1.left_inv hys] using this
    have hpU : p ∈ e1.source ∩ e1 ⁻¹' ball (e1 p) r := ⟨hp1, mem_ball_self hr⟩
    show ∀ᶠ y in 𝓝 p, g y = g p
    filter_upwards [hU] with y hy
    exact (chartAt ℂ (g p)).injOn (hval y hy).1 (hval p hpU).1
      ((hval y hy).2.trans (hval p hpU).2.symm)
  intro hqS
  have hsub : compSet K ⊆ S := by
    by_contra hnot
    obtain ⟨p, hpK, hpnot⟩ := Set.not_subset.1 hnot
    have hne1 : (compSet K ∩ S).Nonempty := ⟨q, hq, hqS⟩
    have hne2 : (compSet K ∩ Sᶜ).Nonempty := ⟨p, hpK, hpnot⟩
    obtain ⟨x, _, hxS, hxSc⟩ := isPreconnected_compSet K S Sᶜ Sopen Sclosed.isOpen_compl
      (fun x _ => by by_cases h : x ∈ S; exact Or.inl h; exact Or.inr h) hne1 hne2
    exact hxSc hxS
  have hlc : IsLocallyConstant (fun x : compSet K => g x.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨x, hx⟩
    have hxS : ∀ᶠ y in 𝓝 x, g y = g x := hsub hx
    exact (continuous_subtype_val.tendsto (⟨x, hx⟩ : compSet K)).eventually hxS
  haveI : PreconnectedSpace (compSet K) := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_compSet K)
  apply hnc
  intro x y hx hy
  exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- Open mapping theorem on a non-constant connected component of `N`. -/
lemma isOpen_image_inter_compSet {g : N → AN.RiemannSphere}
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g) {K : ConnectedComponents N}
    (hnc : ¬ IsConstOn g K) {U : Set N} (hU : IsOpen U) :
    IsOpen (g '' (U ∩ compSet K)) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨q, ⟨hqU, hqK⟩, rfl⟩
  have hrep_nc : ¬ ∀ᶠ z in 𝓝 (chartAt ℂ q q),
      localRep g q z = localRep g q (chartAt ℂ q q) := by
    intro hc
    apply not_eventually_const_of_not_constOn hg hnc hqK
    have h1 := ((chartAt ℂ q).continuousAt (mem_chart_source ℂ q)).eventually hc
    have h2 : ∀ᶠ y in 𝓝 q, g y ∈ (chartAt ℂ (g q)).source :=
      hg.continuous.continuousAt.preimage_mem_nhds
        ((chartAt ℂ (g q)).open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [h1, h2, (chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)]
      with y hy hy2 hy3
    apply (chartAt ℂ (g q)).injOn hy2 (mem_chart_source _ _)
    simpa only [localRep, (chartAt ℂ q).left_inv hy3,
      (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] using hy
  obtain ⟨e1, he1⟩ : ∃ e1 : PartialHomeomorph N ℂ, e1 = chartAt ℂ q := ⟨_, rfl⟩
  have hq1 : q ∈ e1.source := he1 ▸ mem_chart_source ℂ q
  obtain ⟨e2, he2⟩ : ∃ e2 : PartialHomeomorph AN.RiemannSphere ℂ, e2 = chartAt ℂ (g q) := ⟨_, rfl⟩
  have hq2 : g q ∈ e2.source := he2 ▸ mem_chart_source ℂ (g q)
  have hφ := localRep_analyticAt (F := g) (q := q) (hg q)
  rw [← he1] at hφ hrep_nc
  have hopen := hφ.eventually_constant_or_nhds_le_map_nhds.resolve_left hrep_nc
  have hs' : U ∩ compSet K ∈ 𝓝 q := (hU.inter (isOpen_compSet K)).mem_nhds ⟨hqU, hqK⟩
  have h2 : g ⁻¹' e2.source ∈ 𝓝 q :=
    hg.continuous.continuousAt.preimage_mem_nhds (e2.open_source.mem_nhds hq2)
  have ht : e1 '' ((U ∩ compSet K) ∩ g ⁻¹' e2.source ∩ e1.source) ∈ 𝓝 (e1 q) :=
    e1.image_mem_nhds hq1 (inter_mem (inter_mem hs' h2) (e1.open_source.mem_nhds hq1))
  have himg := hopen (image_mem_map (m := localRep g q) ht)
  have hval : localRep g q (e1 q) = e2 (g q) := by
    simp only [localRep, ← he1, ← he2, e1.left_inv hq1]
  rw [hval] at himg
  filter_upwards [(e2.continuousAt hq2).preimage_mem_nhds himg, e2.open_source.mem_nhds hq2]
    with v hv hvs
  obtain ⟨z, ⟨y, ⟨⟨hyU, hy2⟩, hy1⟩, rfl⟩, hz⟩ := hv
  have : e2 (g y) = e2 v := by simpa only [localRep, ← he1, ← he2, e1.left_inv hy1] using hz
  rw [← e2.injOn hy2 hvs this]
  exact ⟨y, hyU, rfl⟩

/-- Every non-constant holomorphic map on a connected component of `N` surjects onto `ℂP¹`. -/
lemma image_compSet_eq_univ {g : N → AN.RiemannSphere}
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g) {K : ConnectedComponents N}
    (hnc : ¬ IsConstOn g K) :
    g '' compSet K = Set.univ := by
  haveI : PreconnectedSpace AN.RiemannSphere :=
    ⟨by simpa using sphere_compl_preconnected ∅ finite_empty⟩
  have hopen : IsOpen (g '' compSet K) := by
    simpa [univ_inter] using isOpen_image_inter_compSet hg hnc isOpen_univ
  have hclosed : IsClosed (g '' compSet K) :=
    ((isCompact_compSet K).image hg.continuous).isClosed
  obtain ⟨x, hx⟩ := nonempty_compSet K
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨g x, x, hx, rfl⟩

/-- If `ι : ℂ → N` is holomorphic and injective on `ball 0 r` (`r > 0`) with `ι 0 = x`, then
`ι '' ball 0 r ∈ 𝓝 x`. -/
lemma image_ball_mem_nhds_of_hol_inj {ι : ℂ → N} {r : ℝ} (hr : 0 < r)
    (hhol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ι (ball 0 r))
    (hinj : Set.InjOn ι (ball 0 r)) :
    ι '' ball 0 r ∈ 𝓝 (ι 0) := by
  let e := chartAt ℂ (ι 0)
  have hx : ι 0 ∈ e.source := mem_chart_source ℂ (ι 0)
  have hcont0 : ContinuousAt ι 0 :=
    hhol.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hφ : AnalyticAt ℂ (e ∘ ι) 0 := by
    have hmd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ι 0 :=
      hhol.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    have h2 := (contMDiffAt_iff.1 hmd).2
    have h3 : ContDiffAt ℂ ω (e ∘ ι) 0 := by
      simpa [e, extChartAt, Function.comp_def, contDiffWithinAt_univ] using h2
    have h4 := (h3.of_le (le_top : (1 : WithTop ℕ∞) ≤ ω)).eventually (by decide)
    exact Complex.analyticAt_iff_eventually_differentiableAt.2
      (h4.mono fun y hy => hy.differentiableAt le_rfl)
  have hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), (e ∘ ι) z = (e ∘ ι) 0 := by
    intro hc
    have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), ι z ∈ e.source :=
      hcont0.preimage_mem_nhds (e.open_source.mem_nhds hx)
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1
      (hc.and (hsrc.and (isOpen_ball.mem_nhds (mem_ball_self hr))))
    set z : ℂ := (((min δ r) / 2 : ℝ) : ℂ)
    have hmin : 0 < min δ r := lt_min hδ hr
    have hz_δ : z ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [min_le_left δ r]
    have hzeq := (hsub z hz_δ).1
    have hzsrc := (hsub z hz_δ).2.1
    have hzr := (hsub z hz_δ).2.2
    have hιeq : ι z = ι 0 := e.injOn hzsrc hx hzeq
    have hz0 : z = 0 := hinj hzr (mem_ball_self hr) hιeq
    have : ((min δ r) / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.1 hz0
    linarith
  have hopen := hφ.eventually_constant_or_nhds_le_map_nhds.resolve_left hnc
  have hpre : ball (0 : ℂ) r ∩ ι ⁻¹' e.source ∈ 𝓝 (0 : ℂ) :=
    inter_mem (isOpen_ball.mem_nhds (mem_ball_self hr))
      (hcont0.preimage_mem_nhds (e.open_source.mem_nhds hx))
  have himg : (e ∘ ι) '' (ball 0 r ∩ ι ⁻¹' e.source) ∈ 𝓝 (e (ι 0)) :=
    hopen (image_mem_map hpre)
  filter_upwards [(e.continuousAt hx).preimage_mem_nhds himg, e.open_source.mem_nhds hx]
    with y hy hys
  obtain ⟨z, ⟨hzr, hzs⟩, hzeq⟩ := hy
  have : ι z = y := e.injOn hzs hys hzeq
  exact ⟨z, hzr, this⟩

end ComponentHolomorphic

/-- A finite connected subset of a `T1Space` is a subsingleton. -/
lemma subsingleton_of_isPreconnected_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hc : IsPreconnected S) (hfin : S.Finite) : S.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have h1 : IsOpen ({a}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  have h2 : IsOpen ((S \ {a})ᶜ : Set X) := (hfin.subset diff_subset).isClosed.isOpen_compl
  have hcov : S ⊆ {a}ᶜ ∪ (S \ {a})ᶜ := by
    intro x _
    by_cases hxa : x = a
    · exact Or.inr (fun h => h.2 hxa)
    · exact Or.inl hxa
  have hdisj : (S ∩ ({a}ᶜ ∩ (S \ {a})ᶜ)).Nonempty → False := by
    rintro ⟨x, hxS, hxa, hxnot⟩
    exact hxnot ⟨hxS, hxa⟩
  have hne1 : (S ∩ {a}ᶜ).Nonempty := ⟨b, hb, fun h => hab h.symm⟩
  have hne2 : (S ∩ (S \ {a})ᶜ).Nonempty := ⟨a, ha, fun h => h.2 rfl⟩
  exact hdisj (hc _ _ h1 h2 hcov hne1 hne2)

/-- Compactness sequential extraction on `closedBall (0 : ℂ) ρ`. -/
lemma closedBall_tendsto_subseq {ρ : ℝ} {z : ℕ → ℂ}
    (hz : ∀ j, z j ∈ closedBall (0 : ℂ) ρ) :
    ∃ z₀ ∈ closedBall (0 : ℂ) ρ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 z₀) :=
  (isCompact_closedBall (0 : ℂ) ρ).tendsto_subseq hz

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Hurwitz

import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TwoMaps

/-! Limit maps on normalizations of two different curves. Adapted from
Node.IsomProper.Assembly.Basic 185–355, 839–1049. Branch sets are independent.
Deligne–Mumford, Theorem 1.11, as used for Pardon 9.1.1.
The source family F over b and target family R over d are independent. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation

/-- A biholomorphism of the complement of a finite set of a compact Riemann surface extends
holomorphically over that set. -/
theorem two_extension {N M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] {B : Set N} (hB : B.Finite) {B₂ : Set M} (h₂ : B₂.Finite)
    (f : N → M) (g : M → N)
    (hf : ∀ z ∉ B, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f z) (hg : ∀ z ∉ B₂, ContinuousAt g z)
    (hgB : ∀ z ∉ B₂, g z ∉ B) (hgf : ∀ z ∉ B, g (f z) = z) :
    ∃ Φ : N → M, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ ∧ ∀ z ∉ B, Φ z = f z := by
  classical
  have hpunct : ∀ z₁ : N, ∀ᶠ z in 𝓝[≠] z₁, z ∉ B := by
    intro z₁
    have h1 : ((B \ {z₁})ᶜ : Set N) ∈ 𝓝 z₁ :=
      (hB.subset diff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hne hwB
    exact hw ⟨hwB, hne⟩
  obtain ⟨U, hU, hUd⟩ := h₂.t2_separation
  have hlim : ∀ z₁ ∈ B, ∃ y, Tendsto f (𝓝[≠] z₁) (𝓝 y) := by
    intro z₁ hz₁
    have hcl : ∀ y, MapClusterPt y (𝓝[≠] z₁) f → y ∈ B₂ := by
      intro y hy
      by_contra hyB
      have hne : (𝓝[≠] z₁ ⊓ comap f (𝓝 y)).NeBot := by
        have h := (mapClusterPt_iff_ultrafilter).1 hy
        obtain ⟨u, hu, huy⟩ := h
        exact neBot_of_le (le_inf hu (tendsto_iff_comap.1 huy))
      have h1 : Tendsto (fun z => g (f z)) (𝓝[≠] z₁ ⊓ comap f (𝓝 y)) (𝓝 (g y)) :=
        (hg y hyB).tendsto.comp (tendsto_comap.mono_left inf_le_right)
      have h2 : Tendsto (fun z => g (f z)) (𝓝[≠] z₁ ⊓ comap f (𝓝 y)) (𝓝 z₁) := by
        refine ((tendsto_id.mono_left nhdsWithin_le_nhds).mono_left inf_le_left).congr' ?_
        refine Filter.Eventually.filter_mono inf_le_left ?_
        filter_upwards [hpunct z₁] with z hz
        exact (hgf z hz).symm
      have e := tendsto_nhds_unique h1 h2
      exact hgB y hyB (e ▸ hz₁)
    set V : Set M := ⋃ y ∈ B₂, U y with hV
    have hVo : IsOpen V := isOpen_biUnion fun y _ => (hU y).2
    have hevV : ∀ᶠ z in 𝓝[≠] z₁, f z ∈ V := by
      by_contra h
      have h' : ∃ᶠ z in 𝓝[≠] z₁, f z ∈ Vᶜ := not_eventually.1 h
      obtain ⟨y, hyV, hy⟩ := exists_clusterPt_frequently hVo.isClosed_compl.isCompact h'
      exact hyV (mem_biUnion (hcl y hy) (hU y).1)
    set χ := chartAt ℂ z₁ with hχ
    have hsymm : Tendsto χ.symm (𝓝[≠] (χ z₁)) (𝓝[≠] z₁) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 := (χ.continuousAt_symm (mem_chart_target ℂ z₁)).tendsto
        rw [χ.left_inv (mem_chart_source ℂ z₁)] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds (mem_chart_target ℂ z₁)),
          self_mem_nhdsWithin] with w hw hne
        intro e
        apply hne
        have e' := congrArg χ (show χ.symm w = z₁ from e)
        rwa [χ.right_inv hw] at e'
    have hgood : ∀ᶠ w in 𝓝[≠] (χ z₁), w ∈ χ.target ∧ χ.symm w ∉ B ∧ f (χ.symm w) ∈ V :=
      (eventually_nhdsWithin_of_eventually_nhds
        (χ.open_target.eventually_mem (mem_chart_target ℂ z₁))).and
        ((hsymm.eventually (hpunct z₁)).and (hsymm.eventually hevV))
    obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hgood)
    set P : Set ℂ := {x : ℂ | 0 < ‖x - χ z₁‖ ∧ ‖x - χ z₁‖ < r} with hP
    have hPg : ∀ w ∈ P, w ∈ χ.target ∧ χ.symm w ∉ B ∧ f (χ.symm w) ∈ V := by
      intro w hw
      refine hrP (by rw [dist_eq_norm]; exact hw.2) ?_
      intro e
      have h1 := hw.1
      rw [show w = χ z₁ from e, sub_self, norm_zero] at h1
      exact lt_irrefl _ h1
    have hPc : IsPreconnected ((fun w => f (χ.symm w)) '' P) := by
      refine (isPreconnected_annulus _ 0 r le_rfl).image _ fun w hw => ?_
      have h1 := hPg w hw
      exact ((hf _ h1.2.1).continuousAt.comp (χ.continuousAt_symm h1.1)).continuousWithinAt
    set w₀ : ℂ := χ z₁ + (r / 2 : ℝ) with hw₀
    have hw₀P : w₀ ∈ P := by
      have e : ‖w₀ - χ z₁‖ = r / 2 := by
        rw [hw₀, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [e]; linarith, by rw [e]; linarith⟩
    obtain ⟨y₁, hy₁B, hy₁⟩ := mem_iUnion₂.1 (hPg w₀ hw₀P).2.2
    have hsub : (fun w => f (χ.symm w)) '' P ⊆ U y₁ := by
      refine hPc.subset_left_of_subset_union (hU y₁).2
        (isOpen_biUnion (s := B₂ \ {y₁}) (f := U) fun y _ => (hU y).2) ?_ ?_
        ⟨_, mem_image_of_mem _ hw₀P, hy₁⟩
      · refine disjoint_iUnion₂_right.2 fun y hy => ?_
        exact hUd hy₁B hy.1 (fun e => hy.2 (mem_singleton_iff.2 e.symm))
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨y, hyB, hy⟩ := mem_iUnion₂.1 (hPg w hw).2.2
        by_cases hyy : y = y₁
        · exact Or.inl (hyy ▸ hy)
        · exact Or.inr (mem_biUnion (show y ∈ B₂ \ {y₁} from ⟨hyB, hyy⟩) hy)
    have hev1 : ∀ᶠ z in 𝓝[≠] z₁, f z ∈ U y₁ := by
      have h1 : χ.source ∩ χ ⁻¹' ball (χ z₁) r ∈ 𝓝 z₁ :=
        inter_mem (χ.open_source.mem_nhds (mem_chart_source ℂ z₁))
          ((χ.continuousAt (mem_chart_source ℂ z₁)).preimage_mem_nhds (ball_mem_nhds _ hr))
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hne
      have hzP : χ z ∈ P := by
        refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun e => hne ?_), ?_⟩
        · exact χ.injOn hz.1 (mem_chart_source ℂ z₁) e
        · rw [← dist_eq_norm]
          exact hz.2
      have := hsub (mem_image_of_mem _ hzP)
      rwa [χ.left_inv hz.1] at this
    refine ⟨y₁, isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ => mem_univ _) fun y _ hy => ?_⟩
    by_contra hne
    have hyB := hcl y hy
    have hmem : y ∈ closure (U y₁) := by
      obtain ⟨u, hu, huy⟩ := (mapClusterPt_iff_ultrafilter).1 hy
      exact mem_closure_of_tendsto huy (hu hev1)
    have hdis : Disjoint (U y) (closure (U y₁)) :=
      (hUd hyB hy₁B hne).closure_right (hU y).2
    exact Set.disjoint_left.1 hdis (hU y).1 hmem
  have hh : ∀ z₁ : N, ∃ y, z₁ ∈ B → Tendsto f (𝓝[≠] z₁) (𝓝 y) := by
    intro z₁
    by_cases hz : z₁ ∈ B
    · exact ⟨_, fun _ => (hlim z₁ hz).choose_spec⟩
    · exact ⟨f z₁, fun h => (hz h).elim⟩
  choose y hy using hh
  refine ⟨fun z => if z ∈ B then y z else f z, ?_, fun z hz => if_neg hz⟩
  intro z₁
  set Φ : N → M := fun z => if z ∈ B then y z else f z with hΦ
  have hBo : IsOpen (Bᶜ : Set N) := hB.isClosed.isOpen_compl
  by_cases hz₁ : z₁ ∈ B
  swap
  · refine (hf z₁ hz₁).congr_of_eventuallyEq ?_
    filter_upwards [hBo.mem_nhds hz₁] with z hz
    exact if_neg hz
  have hΦf : f =ᶠ[𝓝[≠] z₁] Φ := by
    filter_upwards [hpunct z₁] with z hz
    exact (if_neg hz).symm
  have hcont : ContinuousAt Φ z₁ := by
    rw [← continuousWithinAt_compl_self]
    show Tendsto Φ (𝓝[≠] z₁) (𝓝 (Φ z₁))
    rw [show Φ z₁ = y z₁ from if_pos hz₁]
    exact (hy z₁ hz₁).congr' hΦf
  set χ := chartAt ℂ z₁ with hχ
  set χ' := chartAt ℂ (Φ z₁) with hχ'
  set K : ℂ → ℂ := fun w => χ' (Φ (χ.symm w)) with hK
  have hsymm1 : ContinuousAt χ.symm (χ z₁) := χ.continuousAt_symm (mem_chart_target ℂ z₁)
  have hleft : χ.symm (χ z₁) = z₁ := χ.left_inv (mem_chart_source ℂ z₁)
  have hΦc : ContinuousAt (fun w => Φ (χ.symm w)) (χ z₁) :=
    ContinuousAt.comp (g := Φ) (by rw [hleft]; exact hcont) hsymm1
  have hKc : ContinuousAt K (χ z₁) := by
    refine ContinuousAt.comp (g := χ') ?_ hΦc
    rw [hleft]
    exact χ'.continuousAt (mem_chart_source ℂ _)
  have hsymm : Tendsto χ.symm (𝓝[≠] (χ z₁)) (𝓝[≠] z₁) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := hsymm1.tendsto
      rw [hleft] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds (mem_chart_target ℂ z₁)),
        self_mem_nhdsWithin] with w hw hne
      intro e
      apply hne
      have e' := congrArg χ (show χ.symm w = z₁ from e)
      rwa [χ.right_inv hw] at e'
  have hKd : ∀ᶠ w in 𝓝[≠] (χ z₁), DifferentiableAt ℂ K w := by
    have hsrc : ∀ᶠ w in 𝓝 (χ z₁), w ∈ χ.target ∧ Φ (χ.symm w) ∈ χ'.source := by
      refine (χ.open_target.eventually_mem (mem_chart_target ℂ z₁)).and
        (hΦc.preimage_mem_nhds (χ'.open_source.mem_nhds ?_))
      rw [hleft]
      exact mem_chart_source ℂ _
    filter_upwards [nhdsWithin_le_nhds hsrc, hsymm.eventually (hpunct z₁)] with w hw hwB
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm w :=
      (contMDiffOn_chart_symm (x := z₁)).contMDiffAt (χ.open_target.mem_nhds hw.1)
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ (χ.symm w) := by
      refine (hf _ hwB).congr_of_eventuallyEq ?_
      filter_upwards [hBo.mem_nhds hwB] with z hz
      exact if_neg hz
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ' (Φ (χ.symm w)) :=
      (contMDiffOn_chart (x := Φ z₁)).contMDiffAt (χ'.open_source.mem_nhds hw.2)
    have h4 := h3.comp w (h2.comp w h1)
    exact (contMDiffAt_iff_contDiffAt.1 h4).differentiableAt le_top
  have hKa := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hKd hKc
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  have h : ContDiffAt ℂ ω K (χ z₁) := hKa.contDiffAt
  simpa [extChartAt, Function.comp_def, contDiffWithinAt_univ, hK, hχ, hχ'] using h


variable {g n : ℕ} (F R : CurveFamilyData g n)

/-- `S` converges to `f` at the smooth points of the fibre over `b`. -/
def Converges (b : F.B) (d : R.B) (a : ℕ → F.B) (S : ℕ → F.T → R.T) (f : F.T → R.T) : Prop :=
  ∀ p, F.F.proj p = b → p ∈ Sm F → R.F.proj (f p) = d ∧ f p ∈ Sm R ∧
    Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a p) (𝓝 (f p))

theorem two_continuous {b : F.B} {d : R.B} {a : ℕ → F.B} (ha : Tendsto a atTop (𝓝 b))
    {S : ℕ → F.T → R.T} {f : F.T → R.T} (hf : Converges F R b d a S f) {p : F.T} (hp : F.F.proj p = b)
    (hs : p ∈ Sm F) {U : Set R.T} (hU : U ∈ 𝓝 (f p)) :
    ∀ᶠ p' in 𝓝 p, F.F.proj p' = b → p' ∈ Sm F → f p' ∈ U := by
  letI := R.geom.total_hausdorff
  haveI : LocallyCompactSpace R.T := ChartedSpace.locallyCompactSpace (TotalModel g n) R.T
  obtain ⟨C, hC, hCc, hCU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨V, hV, hev⟩ := eventually_Lf_iff F ((hf p hp hs).2.2.eventually hC)
  filter_upwards [eventually_mem_nhds_iff.2 hV] with p' hp' hp'b hp's
  apply hCU
  have := neBot_Lf F b a ha hp'b
  refine hCc.mem_of_tendsto (hf p' hp'b hp's).2.2 ?_
  have h1 : ∀ᶠ z in Lf F a p', z.2 ∈ V := (tendsto_snd_Lf F a p').eventually hp'
  have h2 := (tendsto_fst_Lf F a p').eventually hev
  filter_upwards [h1, h2, eventually_Lf F a p'] with z hz1 hz2 hz3
  exact hz2 z.2 hz1 hz3

/-- The lift of the limit map to the normalization is holomorphic at smooth points. -/
theorem two_hol {b : F.B} {d : R.B} {a : ℕ → F.B} {c : ℕ → R.B} (ha : Tendsto a atTop (𝓝 b))
    {S : ℕ → F.T → R.T} (hS : BiFam F R a c S) {f : F.T → R.T} (hf : Converges F R b d a S f)
    (Ft : (F.obj b).val.curve.N → (R.obj d).val.curve.N)
    (hFt : ∀ z, mu F b z ∈ Sm F → mu R d (Ft z) = f (mu F b z))
    (z₀ : (F.obj b).val.curve.N) (hz₀ : mu F b z₀ ∈ Sm F) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Ft z₀ := by
  letI := F.geom.total_hausdorff
  letI := R.geom.total_hausdorff
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  set p : F.T := mu F b z₀ with hpdef
  have hp : F.F.proj p = b := proj_mu F b z₀
  obtain ⟨hqb, hqs, -⟩ := hf p hp hz₀
  set q : R.T := f p with hqdef
  obtain ⟨Φ, hΦs, hΦp, hΦh, hΦi, hΦo⟩ := exists_disc F b hp hz₀
  obtain ⟨Φ', hΦ's, hΦ'p, hΦ'h, hΦ'i, hΦ'o⟩ := exists_disc R d hqb hqs
  set e := chartAt (BaseModel g n) b with he
  have hbs : b ∈ e.source := mem_chart_source _ b
  have h0 : (e b, (0 : ℂ)) ∈ Φ.target := hΦp ▸ Φ.map_source hΦs
  have hD0 : Φ.symm (e b, 0) = p := by rw [← hΦp, Φ.left_inv hΦs]
  -- a disc on which the limit stays in the second chart
  have hr : ∀ᶠ w in 𝓝 (0 : ℂ), (e b, w) ∈ Φ.target ∧ Φ.symm (e b, w) ∈ Sm F ∧
      f (Φ.symm (e b, w)) ∈ Φ'.source := by
    have hc : ContinuousAt (fun w : ℂ => (e b, w)) 0 := continuousAt_const.prod continuousAt_id
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), (e b, w) ∈ Φ.target :=
      hc.preimage_mem_nhds (Φ.open_target.mem_nhds h0)
    have hD : Tendsto (fun w : ℂ => Φ.symm (e b, w)) (𝓝 0) (𝓝 p) := by
      have h2 := (Φ.continuousAt_symm h0).tendsto.comp hc.tendsto
      rwa [hD0] at h2
    have h3 := two_continuous F R ha hf hp hz₀ (Φ'.open_source.mem_nhds hΦ's)
    filter_upwards [h1, hD.eventually (F.geom.open_smooth.mem_nhds (show p ∈ Sm F from hz₀)),
      hD.eventually h3] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3 (disc_proj F hΦo hbs hw1) hw2⟩
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff_ball.1 hr
  set G : ℂ → ℂ := fun w => (Φ' (f (Φ.symm (e b, w)))).2 with hGdef
  set h : ℕ → ℂ → ℂ := fun k w => (Φ' (S k (Φ.symm (e (a k), w)))).2 with hhdef
  -- joint convergence
  have hDL : ∀ x ∈ ball (0 : ℂ) r,
      Tendsto (fun z : ℕ × ℂ => (z.1, Φ.symm (e (a z.1), z.2))) (atTop ×ˢ 𝓝 x)
        (Lf F a (Φ.symm (e b, x))) := by
    intro x hx
    have hxt := (hr x hx).1
    have h1 : Tendsto (fun z : ℕ × ℂ => (e (a z.1), z.2)) (atTop ×ˢ 𝓝 x) (𝓝 (e b, x)) :=
      (((e.continuousAt hbs).tendsto.comp ha).comp tendsto_fst).prod_mk_nhds tendsto_snd
    refine tendsto_Lf F _ _ tendsto_fst ((Φ.continuousAt_symm hxt).tendsto.comp h1) ?_
    have h2 : ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 x, a z.1 ∈ e.source :=
      (ha.eventually (e.open_source.mem_nhds hbs)).prod_inl _
    filter_upwards [h2, h1.eventually (Φ.open_target.mem_nhds hxt)] with z hz1 hz2
    exact disc_proj F hΦo hz1 hz2
  have hSL : ∀ x ∈ ball (0 : ℂ) r,
      Tendsto (fun z : ℕ × ℂ => S z.1 (Φ.symm (e (a z.1), z.2))) (atTop ×ˢ 𝓝 x)
        (𝓝 (f (Φ.symm (e b, x)))) := by
    intro x hx
    have h1 := hf _ (disc_proj F hΦo hbs (hr x hx).1) (hr x hx).2.1
    exact h1.2.2.comp (hDL x hx)
  have hjoint : ∀ x ∈ ball (0 : ℂ) (r / 2),
      Tendsto (fun z : ℕ × ℂ => h z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (G x)) := by
    intro x hx
    have hx' : x ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hx
    have hc : ContinuousAt (fun t => (Φ' t).2) (f (Φ.symm (e b, x))) :=
      continuous_snd.continuousAt.comp (Φ'.continuousAt (hr x hx').2.2)
    exact hc.tendsto.comp (hSL x hx')
  -- uniformity on the half disc
  have hunif : ∀ᶠ k in atTop, ∀ w ∈ closedBall (0 : ℂ) (r / 2),
      a k ∈ e.source ∧ (e (a k), w) ∈ Φ.target ∧ Φ.symm (e (a k), w) ∈ Sm F ∧
        S k (Φ.symm (e (a k), w)) ∈ Φ'.source := by
    have hloc : ∀ x ∈ closedBall (0 : ℂ) (r / 2), ∃ V ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ w ∈ V,
        a k ∈ e.source ∧ (e (a k), w) ∈ Φ.target ∧ Φ.symm (e (a k), w) ∈ Sm F ∧
          S k (Φ.symm (e (a k), w)) ∈ Φ'.source := by
      intro x hx
      have hx' : x ∈ ball (0 : ℂ) r := closedBall_subset_ball (by linarith) hx
      have hxt := (hr x hx').1
      have h1 : Tendsto (fun z : ℕ × ℂ => (e (a z.1), z.2)) (atTop ×ˢ 𝓝 x) (𝓝 (e b, x)) :=
        (((e.continuousAt hbs).tendsto.comp ha).comp tendsto_fst).prod_mk_nhds tendsto_snd
      have h2 : ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 x, a z.1 ∈ e.source :=
        (ha.eventually (e.open_source.mem_nhds hbs)).prod_inl _
      have h3 := h1.eventually (Φ.open_target.mem_nhds hxt)
      have h4 := ((tendsto_snd_Lf F a _).comp (hDL x hx')).eventually
        (F.geom.open_smooth.mem_nhds (hr x hx').2.1)
      have h5 := (hSL x hx').eventually (Φ'.open_source.mem_nhds (hr x hx').2.2)
      have h6 := h2.and (h3.and (h4.and h5))
      obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 h6
      refine ⟨{w | pb w}, hpb, ?_⟩
      filter_upwards [hpa] with k hk w hw
      exact hP hk hw
    choose! V hV hVk using hloc
    obtain ⟨t, ht, hcover⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).elim_nhds_subcover V hV
    have h1 : ∀ᶠ k in atTop, ∀ x ∈ t, ∀ w ∈ V x,
        a k ∈ e.source ∧ (e (a k), w) ∈ Φ.target ∧ Φ.symm (e (a k), w) ∈ Sm F ∧
          S k (Φ.symm (e (a k), w)) ∈ Φ'.source :=
      (eventually_all_finset t).2 fun x hx => hVk x (ht x hx)
    filter_upwards [h1] with k hk w hw
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcover hw)
    exact hk x hx w hwx
  have hhd : ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball (0 : ℂ) (r / 2)) := by
    filter_upwards [hunif] with k hk w₁ hw₁
    refine DifferentiableAt.differentiableWithinAt ?_
    obtain ⟨hak, ht, hsm, hsrc⟩ := hk w₁ (ball_subset_closedBall hw₁)
    obtain ⟨L, hL, hLS⟩ := hS.holo k
    have hball : ∀ᶠ w in 𝓝 w₁, w ∈ closedBall (0 : ℂ) (r / 2) :=
      mem_of_superset (isOpen_ball.mem_nhds hw₁) ball_subset_closedBall
    have hD : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Φ.symm (e (a k), w)) w₁ := by
      have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun w : ℂ => (e (a k), w)) :=
        (contDiff_const.prod contDiff_id).contMDiff
      exact (hΦi.contMDiffAt (Φ.open_target.mem_nhds ht)).comp w₁ (h1 w₁)
    have hfib : ∀ᶠ w in 𝓝 w₁, F.F.proj (Φ.symm (e (a k), w)) = a k := by
      filter_upwards [hball] with w hw
      exact disc_proj F hΦo hak (hk w hw).2.1
    obtain ⟨ℓ, hℓ, hℓD⟩ := exists_local_lift F (a k) _ w₁ hD hfib hsm
    have hmu : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => mu R (c k) (L (ℓ w))) w₁ :=
      (contMDiff_mu R (c k) _).comp w₁ ((hL _).comp w₁ hℓ)
    have heq : (fun w => S k (Φ.symm (e (a k), w))) =ᶠ[𝓝 w₁] fun w => mu R (c k) (L (ℓ w)) := by
      filter_upwards [hℓD] with w hw
      rw [← hw, hLS]
    have hSD := hmu.congr_of_eventuallyEq heq
    have hv : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun t => (Φ' t).2)
        (S k (Φ.symm (e (a k), w₁))) :=
      (ContinuousLinearMap.snd ℂ (BaseModel g n) ℂ).contMDiff.contMDiffAt.comp _
        (hΦ'h.contMDiffAt (Φ'.open_source.mem_nhds hsrc))
    exact (contMDiffAt_iff_contDiffAt.1 (hv.comp w₁ hSD)).differentiableAt le_top
  have hGd : DifferentiableOn ℂ G (ball (0 : ℂ) (r / 2)) :=
    (tendstoLocallyUniformlyOn_of_joint isOpen_ball hjoint).differentiableOn hhd isOpen_ball
  -- read the limit through the second chart
  set u : (F.obj b).val.curve.N → ℂ := fun z => (Φ (mu F b z)).2 with hudef
  have hμs : mu F b z₀ ∈ Φ.source := hΦs
  have hu : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u z₀ :=
    (ContinuousLinearMap.snd ℂ (BaseModel g n) ℂ).contMDiff.contMDiffAt.comp _
      ((hΦh.contMDiffAt (Φ.open_source.mem_nhds hμs)).comp z₀ (contMDiff_mu F b z₀))
  have hu0 : u z₀ = 0 := by
    show (Φ p).2 = 0
    rw [hΦp]
  have hGa : ContDiffAt ℂ ω G 0 :=
    (hGd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).contDiffAt
  have h0' : (chartAt (BaseModel g n) d d, G 0) ∈ Φ'.target := by
    have h1 : G 0 = 0 := by
      show (Φ' (f (Φ.symm (e b, 0)))).2 = 0
      rw [hD0, ← hqdef, hΦ'p]
    rw [h1, ← hΦ'p]
    exact Φ'.map_source hΦ's
  have hGu : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => G (u z)) z₀ := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω G (u z₀) := by
      rw [hu0]
      exact hGa.contMDiffAt
    exact h1.comp z₀ hu
  have ht : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun z => Φ'.symm (chartAt (BaseModel g n) d d, G (u z))) z₀ := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun z => (chartAt (BaseModel g n) d d, G (u z))) z₀ :=
      contMDiffAt_const.prod_mk_space hGu
    have h2 : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ'.symm
        (chartAt (BaseModel g n) d d, G (u z₀)) := by
      rw [hu0]
      exact hΦ'i.contMDiffAt (Φ'.open_target.mem_nhds h0')
    exact h2.comp z₀ h1
  have hnear : ∀ᶠ z in 𝓝 z₀, mu F b z ∈ Φ.source ∧ mu F b z ∈ Sm F ∧ u z ∈ ball (0 : ℂ) r := by
    have hμc := (contMDiff_mu F b).continuous.continuousAt (x := z₀)
    refine Filter.Eventually.and (hμc.preimage_mem_nhds (Φ.open_source.mem_nhds hμs))
      (Filter.Eventually.and
        (hμc.preimage_mem_nhds (F.geom.open_smooth.mem_nhds (show p ∈ Sm F from hz₀)))
        (hu.continuousAt.preimage_mem_nhds ?_))
    rw [hu0]
    exact ball_mem_nhds _ hr0
  have hval : ∀ᶠ z in 𝓝 z₀, f (mu F b z) = Φ'.symm (chartAt (BaseModel g n) d d, G (u z)) ∧ mu F b z ∈ Sm F := by
    filter_upwards [hnear] with z hz
    have hD : Φ.symm (e b, u z) = mu F b z := by
      have h1 : Φ (mu F b z) = (e b, u z) := by
        refine Prod.ext ?_ rfl
        rw [(hΦo _ hz.1).2, proj_mu]
      rw [← h1, Φ.left_inv hz.1]
    have hsrc := (hr (u z) hz.2.2).2.2
    rw [hD] at hsrc
    have h2 : Φ' (f (mu F b z)) = (chartAt (BaseModel g n) d d, G (u z)) := by
      refine Prod.ext ?_ ?_
      · rw [(hΦ'o _ hsrc).2, (hf _ (proj_mu F b z) hz.2.1).1]
      · show _ = (Φ' (f (Φ.symm (e b, u z)))).2
        rw [hD]
    exact ⟨by rw [← h2, Φ'.left_inv hsrc], hz.2.1⟩
  have htfib : ∀ᶠ z in 𝓝 z₀, R.F.proj (Φ'.symm (chartAt (BaseModel g n) d d, G (u z))) = d := by
    filter_upwards [hval] with z hz
    rw [← hz.1]
    exact (hf _ (proj_mu F b z) hz.2).1
  have htsm : Φ'.symm (chartAt (BaseModel g n) d d, G (u z₀)) ∈ Sm R := by
    rw [← hval.self_of_nhds.1]
    exact hqs
  obtain ⟨ℓ, hℓ, hℓt⟩ := exists_local_lift R d _ z₀ ht htfib htsm
  refine hℓ.congr_of_eventuallyEq ?_
  filter_upwards [hval, hℓt] with z hz hz'
  have h1 : mu R d (Ft z) = mu R d (ℓ z) := by
    rw [hFt z hz.2, hz.1, hz']
  refine mu_smooth_unique R d ?_ h1
  rw [hFt z hz.2]
  exact (hf _ (proj_mu F b z) hz.2).2.1

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation

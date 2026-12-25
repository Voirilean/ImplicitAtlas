import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Cover

/-!
# Properness of the isomorphism functor from limits at smooth points

Deligne–Mumford 1969, §1, Theorem (1.11).  Suppose that every sequence of isomorphisms between
fibres over points tending to `b` has a subsequence converging at the smooth points of the central
fibre to smooth points.  Then isomorphisms between fibres near `b` are uniformly close to
automorphisms of the central fibre.

Applying the hypothesis to the isomorphisms and to their inverses gives mutually inverse limit maps
on the smooth part of the central fibre.  They are holomorphic by Weierstrass convergence, extend
over the finitely many node preimages, and the connectedness of the plumbing necks shows that the
extension respects the pairing of node preimages.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

/-! ### Plane topology and convergence -/

/-- An open annulus in the plane is preconnected. -/
theorem isPreconnected_annulus (c : ℂ) (r R : ℝ) (hr : 0 ≤ r) :
    IsPreconnected {x : ℂ | r < ‖x - c‖ ∧ ‖x - c‖ < R} := by
  have h : {x : ℂ | r < ‖x - c‖ ∧ ‖x - c‖ < R} =
      (fun q : ℝ × ℝ => c + (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo r R ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(‖x - c‖, Complex.arg (x - c)), ⟨⟨h1, h2⟩, trivial⟩, ?_⟩
      show c + (‖x - c‖ : ℂ) * Complex.exp (Complex.arg (x - c) * Complex.I) = x
      rw [Complex.norm_eq_abs, Complex.abs_mul_exp_arg_mul_I, add_sub_cancel]
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have e : ‖c + (ρ : ℂ) * Complex.exp (θ * Complex.I) - c‖ = ρ := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hr.trans h1.le)]
      exact ⟨by rw [e]; exact h1, by rw [e]; exact h2⟩
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- The plumbing neck `{x y = t, |x|, |y| < ε}` is preconnected. -/
theorem isPreconnected_neck {ε : ℝ} (hε : 0 < ε) (t : ℂ) :
    IsPreconnected {q : ℂ × ℂ | ‖q.1‖ < ε ∧ ‖q.2‖ < ε ∧ q.1 * q.2 = t} := by
  by_cases h0 : t = 0
  · have h : {q : ℂ × ℂ | ‖q.1‖ < ε ∧ ‖q.2‖ < ε ∧ q.1 * q.2 = t} =
        (fun x : ℂ => (x, (0 : ℂ))) '' ball 0 ε ∪ (fun y : ℂ => ((0 : ℂ), y)) '' ball 0 ε := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hx, hy, hxy⟩
        rw [h0] at hxy
        rcases mul_eq_zero.1 hxy with h | h
        · exact Or.inr ⟨y, mem_ball_zero_iff.2 hy, Prod.ext h.symm rfl⟩
        · exact Or.inl ⟨x, mem_ball_zero_iff.2 hx, Prod.ext rfl h.symm⟩
      · rintro (⟨x', hx', h⟩ | ⟨y', hy', h⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          exact ⟨mem_ball_zero_iff.1 hx', by simpa using hε, by simp [h0]⟩
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          exact ⟨by simpa using hε, mem_ball_zero_iff.1 hy', by simp [h0]⟩
    rw [h]
    refine IsPreconnected.union ((0 : ℂ), (0 : ℂ)) ⟨0, mem_ball_self hε, rfl⟩
      ⟨0, mem_ball_self hε, rfl⟩ ?_ ?_
    · refine (convex_ball (0 : ℂ) ε).isPreconnected.image _ (Continuous.continuousOn ?_)
      fun_prop
    · refine (convex_ball (0 : ℂ) ε).isPreconnected.image _ (Continuous.continuousOn ?_)
      fun_prop
  · have htpos : 0 < ‖t‖ := norm_pos_iff.2 h0
    have h : {q : ℂ × ℂ | ‖q.1‖ < ε ∧ ‖q.2‖ < ε ∧ q.1 * q.2 = t} =
        (fun x : ℂ => (x, t / x)) '' {x : ℂ | ‖t‖ / ε < ‖x - 0‖ ∧ ‖x - 0‖ < ε} := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hx, hy, hxy⟩
        change x * y = t at hxy
        change ‖x‖ < ε at hx
        change ‖y‖ < ε at hy
        have hx0 : x ≠ 0 := by
          intro hx0
          rw [hx0, zero_mul] at hxy
          exact h0 hxy.symm
        have hy' : t / x = y := by rw [← hxy, mul_div_cancel_left₀ _ hx0]
        refine ⟨x, ⟨?_, by rwa [sub_zero]⟩, Prod.ext rfl hy'⟩
        rw [sub_zero, div_lt_iff₀ hε, ← hxy, norm_mul]
        exact mul_lt_mul_of_pos_left hy (norm_pos_iff.2 hx0)
      · rintro ⟨x', ⟨h1, h2⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        rw [sub_zero] at h1 h2
        have hx0 : 0 < ‖x'‖ := lt_trans (div_pos htpos hε) h1
        refine ⟨h2, ?_, mul_div_cancel₀ _ (norm_pos_iff.1 hx0)⟩
        change ‖t / x'‖ < ε
        rw [norm_div, div_lt_iff₀ hx0]
        rw [div_lt_iff₀ hε] at h1
        linarith [mul_comm ε ‖x'‖]
    rw [h]
    refine (isPreconnected_annulus 0 _ _ (div_nonneg (norm_nonneg _) hε.le)).image _ ?_
    refine continuousOn_id.prod (continuousOn_const.div continuousOn_id fun x hx => ?_)
    have : 0 < ‖x - 0‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hε.le) hx.1
    rw [sub_zero] at this
    exact norm_pos_iff.1 this

theorem exists_clusterPt_frequently {X ι : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {l : Filter ι} {u : ι → X} (h : ∃ᶠ i in l, u i ∈ K) :
    ∃ x ∈ K, MapClusterPt x l u := by
  have h' : (Filter.map u l ⊓ 𝓟 K).NeBot := frequently_mem_iff_neBot.1 (frequently_map.2 h)
  obtain ⟨x, hx, hc⟩ := hK.exists_clusterPt (f := Filter.map u l ⊓ 𝓟 K) inf_le_right
  exact ⟨x, hx, hc.mono inf_le_left⟩

/-- Continuous convergence on an open set is locally uniform convergence. -/
theorem tendstoLocallyUniformlyOn_of_joint {h : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s)
    (H : ∀ x ∈ s, Tendsto (fun z : ℕ × ℂ => h z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (G x))) :
    TendstoLocallyUniformlyOn h G atTop s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have h1 : ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 x, z.2 ∈ s ∧ dist (h z.1 z.2) (G x) < ε / 3 :=
    ((hs.eventually_mem hx).prod_inr _).and
      (Metric.tendsto_nhds.1 (H x hx) _ (by positivity))
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpa
  have hG : ∀ w, pb w → dist (G w) (G x) ≤ ε / 3 := by
    intro w hw
    have hws : w ∈ s := (hP (hN N le_rfl) hw).1
    have hlim : Tendsto (fun k : ℕ => h k w) atTop (𝓝 (G w)) :=
      (H w hws).comp (tendsto_id.prod_mk tendsto_const_nhds)
    refine le_of_tendsto (hlim.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (hP (hN k hk) hw).2.le
  refine ⟨{w | pb w}, mem_nhdsWithin_of_mem_nhds hpb, ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk w hw
  have a1 := (hP (hN k hk) hw).2
  have a2 := hG w hw
  have a3 := dist_triangle (G w) (G x) (h k w)
  rw [dist_comm (G x)] at a3
  linarith

/-! ### Holomorphic maps and Riemann surfaces -/

theorem hasMFDerivAt_real {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M'] {f : M → M'} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x
      ((show E →L[ℂ] E' from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x).restrictScalars ℝ) := by
  have h1 := hf.hasMFDerivAt
  refine ⟨h1.1, ?_⟩
  have h := h1.2
  simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    Set.range_id] at h ⊢
  exact h.restrictScalars ℝ

/-- A Riemann surface has no isolated points. -/
theorem neBot_punctured {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] (z : N) :
    (𝓝[≠] z).NeBot := by
  set χ := chartAt ℂ z with hχ
  have h : Tendsto χ.symm (𝓝[≠] (χ z)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (χ.continuousAt_symm (mem_chart_target ℂ z)).tendsto
      rw [χ.left_inv (mem_chart_source ℂ z)] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds (mem_chart_target ℂ z)),
        self_mem_nhdsWithin] with w hw hne
      intro e
      apply hne
      have e' := congrArg χ (show χ.symm w = z from e)
      rwa [χ.right_inv hw] at e'
  exact h.neBot

theorem dense_compl_finite {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N]
    {B : Set N} (hB : B.Finite) : Dense Bᶜ := by
  intro z
  have := neBot_punctured z
  have h : ∀ᶠ w in 𝓝[≠] z, w ∈ Bᶜ := by
    have h1 : ((B \ {z})ᶜ : Set N) ∈ 𝓝 z :=
      (hB.subset diff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hne hwB
    exact hw ⟨hwB, hne⟩
  exact mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) h

/-- A biholomorphism of the complement of a finite set of a compact Riemann surface extends
holomorphically over that set. -/
theorem exists_extension {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] {B : Set N} (hB : B.Finite) (f g : N → N)
    (hf : ∀ z ∉ B, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f z) (hg : ∀ z ∉ B, ContinuousAt g z)
    (hgB : ∀ z ∉ B, g z ∉ B) (hgf : ∀ z ∉ B, g (f z) = z) :
    ∃ Φ : N → N, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ ∧ ∀ z ∉ B, Φ z = f z := by
  classical
  have hpunct : ∀ z₁ : N, ∀ᶠ z in 𝓝[≠] z₁, z ∉ B := by
    intro z₁
    have h1 : ((B \ {z₁})ᶜ : Set N) ∈ 𝓝 z₁ :=
      (hB.subset diff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hne hwB
    exact hw ⟨hwB, hne⟩
  obtain ⟨U, hU, hUd⟩ := hB.t2_separation
  have hlim : ∀ z₁ ∈ B, ∃ y, Tendsto f (𝓝[≠] z₁) (𝓝 y) := by
    intro z₁ hz₁
    have hcl : ∀ y, MapClusterPt y (𝓝[≠] z₁) f → y ∈ B := by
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
    set V : Set N := ⋃ y ∈ B, U y with hV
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
        (isOpen_biUnion (s := B \ {y₁}) (f := U) fun y _ => (hU y).2) ?_ ?_
        ⟨_, mem_image_of_mem _ hw₀P, hy₁⟩
      · refine disjoint_iUnion₂_right.2 fun y hy => ?_
        exact hUd hy₁B hy.1 (fun e => hy.2 (mem_singleton_iff.2 e.symm))
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨y, hyB, hy⟩ := mem_iUnion₂.1 (hPg w hw).2.2
        by_cases hyy : y = y₁
        · exact Or.inl (hyy ▸ hy)
        · exact Or.inr (mem_biUnion (show y ∈ B \ {y₁} from ⟨hyB, hyy⟩) hy)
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
  choose! y hy using hlim
  refine ⟨fun z => if z ∈ B then y z else f z, ?_, fun z hz => if_neg hz⟩
  intro z₁
  set Φ : N → N := fun z => if z ∈ B then y z else f z with hΦ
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

/-! ### The fibres of the family -/

variable {g n : ℕ} (F : CurveFamilyData g n)

/-- The normalization of the fibre over `s`, mapped to the total space. -/
def mu (s : F.B) (z : (F.obj s).val.curve.N) : F.T := (F.realise s ((F.obj s).val.curve.ν z)).val

/-- The smooth locus of the projection. -/
abbrev Sm : Set F.T := F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)

theorem proj_mu (s : F.B) (z : (F.obj s).val.curve.N) : F.F.proj (mu F s z) = s :=
  (F.realise s _).property

theorem mu_eq (s : F.B) (z : (F.obj s).val.curve.N) :
    mu F s z = ((F.geom.norm s).ν (F.norm s z)).val :=
  congrArg Subtype.val (F.descent s z)

theorem contMDiff_mu (s : F.B) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (mu F s) := by
  have h : mu F s = (fun z => ((F.geom.norm s).ν z).val) ∘ F.norm s := funext (mu_eq F s)
  rw [h]
  exact (F.holNorm s).comp (F.norm s).contMDiff

theorem mu_eq_iff (s : F.B) (z w : (F.obj s).val.curve.N) :
    mu F s z = mu F s w ↔ (F.obj s).val.curve.ν z = (F.obj s).val.curve.ν w := by
  constructor
  · exact fun h => (F.realise s).injective (Subtype.ext h)
  · exact fun h => by rw [mu, mu, h]

theorem mu_smooth_unique (s : F.B) {z w : (F.obj s).val.curve.N} (hz : mu F s z ∈ Sm F)
    (h : mu F s z = mu F s w) : z = w := by
  have h' : (F.geom.norm s).ν (F.norm s z) = (F.geom.norm s).ν (F.norm s w) := by
    apply Subtype.ext
    rw [← mu_eq, ← mu_eq]
    exact h
  exact (F.norm s).injective ((F.geom.norm s).unique_lift _ _ (mu_eq F s z ▸ hz) h')

theorem mu_surj (s : F.B) {p : F.T} (hp : F.F.proj p = s) : ∃ z, mu F s z = p := by
  obtain ⟨z, hz⟩ := (F.obj s).val.curve.ν_surjective ((F.realise s).symm ⟨p, hp⟩)
  exact ⟨z, by rw [mu, hz, Homeomorph.apply_symm_apply]⟩

theorem mem_branch (s : F.B) {z : (F.obj s).val.curve.N} (hz : mu F s z ∉ Sm F) :
    z ∈ (F.obj s).val.curve.branchPoints := by
  obtain ⟨u, v, huv, hq⟩ := (F.geom.norm s).two_lifts ((F.geom.norm s).ν (F.norm s z))
    (mu_eq F s z ▸ hz)
  have hkey : ∀ t, (F.geom.norm s).ν t = (F.geom.norm s).ν (F.norm s z) →
      (F.obj s).val.curve.ν ((F.norm s).symm t) = (F.obj s).val.curve.ν z := by
    intro t ht
    apply (F.realise s).injective
    rw [F.descent, F.descent, (F.norm s).apply_symm_apply, ht]
  rcases (hq (F.norm s z)).1 rfl with h | h
  · refine ⟨(F.norm s).symm v, ?_, (hkey v ((hq v).2 (Or.inr rfl))).symm⟩
    intro e
    apply huv
    rw [← h, e, (F.norm s).apply_symm_apply]
  · refine ⟨(F.norm s).symm u, ?_, (hkey u ((hq u).2 (Or.inl rfl))).symm⟩
    intro e
    apply huv
    rw [← h, e, (F.norm s).apply_symm_apply]

theorem mem_branch_iff (s : F.B) (z : (F.obj s).val.curve.N) :
    z ∈ (F.obj s).val.curve.branchPoints ↔ mu F s z ∉ Sm F := by
  refine ⟨fun ⟨w, hne, h⟩ hz => hne (mu_smooth_unique F s hz ((mu_eq_iff F s z w).2 h)),
    mem_branch F s⟩

theorem finite_branch (s : F.B) : (F.obj s).val.curve.branchPoints.Finite := by
  set Γ := (F.obj s).val.curve with hΓ
  have hfib : ∀ c : Γ.C, (Γ.ν ⁻¹' {c}).Finite := by
    intro c
    by_cases h : ∃ a a', a ≠ a' ∧ Γ.ν a = c ∧ Γ.ν a' = c
    · obtain ⟨a, a', hne, ha, ha'⟩ := h
      refine (Set.toFinite {a, a'}).subset fun x hx => ?_
      have hx' : Γ.ν x = c := hx
      rcases Γ.fibre_le_two a a' x (ha.trans ha'.symm) (ha.trans hx'.symm) with h | h | h
      · exact absurd h hne
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · refine Set.Subsingleton.finite fun x hx y hy => ?_
      by_contra hne
      exact h ⟨x, y, hne, hx, hy⟩
  have hn : Γ.nodes.Finite := Γ.nodes_finite
  refine (hn.biUnion (t := fun c => Γ.ν ⁻¹' {c}) fun c _ => hfib c).subset ?_
  rintro a ⟨a', hne, h⟩
  exact Set.mem_biUnion (show Γ.ν a ∈ Γ.nodes from ⟨a, a', hne, rfl, h.symm⟩) rfl

/-- A holomorphic map into the smooth part of a fibre lifts holomorphically to its
normalization. -/
theorem exists_local_lift {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℂ EM] {M : Type*}
    [TopologicalSpace M] [ChartedSpace EM M] (s : F.B) (h : M → F.T) (m₀ : M)
    (hh : ContMDiffAt 𝓘(ℂ, EM) 𝓘(ℂ, TotalModel g n) ω h m₀)
    (hfib : ∀ᶠ m in 𝓝 m₀, F.F.proj (h m) = s) (hsm : h m₀ ∈ Sm F) :
    ∃ ℓ : M → (F.obj s).val.curve.N, ContMDiffAt 𝓘(ℂ, EM) 𝓘(ℂ, ℂ) ω ℓ m₀ ∧
      ∀ᶠ m in 𝓝 m₀, mu F s (ℓ m) = h m := by
  letI := F.geom.total_hausdorff
  obtain ⟨z₀, hz₀⟩ := mu_surj F s hfib.self_of_nhds
  have hμd : ∀ z, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (mu F s) z := fun z =>
    (contMDiff_mu F s z).mdifferentiableAt le_top
  set D : ℂ →L[ℂ] TotalModel g n := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (mu F s) z₀ with hDdef
  have hD : D 1 ≠ 0 := by
    intro h0
    set ν0 : (F.geom.norm s).surface.carrier → F.T := fun z => ((F.geom.norm s).ν z).val with hν0
    have hν0d : ∀ z, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν0 z := fun z =>
      (F.holNorm s z).mdifferentiableAt le_top
    have hNd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm s) z₀ :=
      ((F.norm s).contMDiff z₀).mdifferentiableAt le_top
    set E : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm s) z₀ with hE
    set G : ℂ →L[ℂ] TotalModel g n :=
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ν0 (F.norm s z₀) with hG
    have hcomp : ∀ v : ℂ, D v = G (E v) := by
      intro v
      have e : mu F s = ν0 ∘ F.norm s := funext (mu_eq F s)
      rw [hDdef, e, mfderiv_comp z₀ (hν0d _) hNd]
      rfl
    have hGinj : Function.Injective G := by
      intro u v huv
      refine (F.geom.norm s).immersion (F.norm s z₀) ?_
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν0 (F.norm s z₀) u =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν0 (F.norm s z₀) v
      rw [(hasMFDerivAt_real (hν0d _)).mfderiv]
      exact huv
    have hE1 : E 1 = 0 := hGinj (((hcomp 1).symm.trans h0).trans (map_zero G).symm)
    have hEinj : Function.Injective E := by
      have hsd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm s).symm (F.norm s z₀) :=
        ((F.norm s).symm.contMDiff _).mdifferentiableAt le_top
      have h := mfderiv_comp z₀ hsd hNd
      have e : (F.norm s).symm ∘ F.norm s = id := funext (F.norm s).symm_apply_apply
      rw [e, mfderiv_id] at h
      set E' : ℂ →L[ℂ] ℂ :=
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm s).symm (F.norm s z₀) with hE'
      have key : ∀ x : ℂ, E' (E x) = x := fun x =>
        (congrArg (fun L : ℂ →L[ℂ] ℂ => L x) h).symm
      intro u v huv
      rw [← key u, ← key v, huv]
    exact one_ne_zero (hEinj (hE1.trans (map_zero E).symm))
  obtain ⟨k, hk⟩ : ∃ k, D 1 k ≠ 0 := Function.ne_iff.mp hD
  set κ := chartAt (TotalModel g n) (mu F s z₀) with hκ
  set Λ : F.T → ℂ := fun t => κ t k with hΛdef
  have hΛ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Λ κ.source := by
    have hp : ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (3 * g + n - 3 + 1) => ℂ) k) :=
      ContinuousLinearMap.contMDiff _
    exact hp.comp_contMDiffOn (contMDiffOn_chart (x := mu F s z₀))
  have hq0 : mu F s z₀ ∈ κ.source := mem_chart_source _ _
  set χ := chartAt ℂ z₀ with hχ
  have hleft : χ.symm (χ z₀) = z₀ := χ.left_inv (mem_chart_source ℂ z₀)
  set H : ℂ → TotalModel g n := fun w => κ (mu F s (χ.symm w)) with hHdef
  have hsymm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm (χ z₀) :=
    (contMDiffOn_chart_symm (x := z₀)).contMDiffAt
      (χ.open_target.mem_nhds (mem_chart_target ℂ z₀))
  have hH : ContDiffAt ℂ ω H (χ z₀) := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => mu F s (χ.symm w)) (χ z₀) :=
      (contMDiff_mu F s _).comp (χ z₀) hsymm
    have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω κ
        (mu F s (χ.symm (χ z₀))) := by
      rw [hleft]
      exact (contMDiffOn_chart (x := mu F s z₀)).contMDiffAt (κ.open_source.mem_nhds hq0)
    exact contMDiffAt_iff_contDiffAt.1 (h2.comp (χ z₀) h1)
  have hDH : D = fderiv ℂ H (χ z₀) := by
    rw [hDdef, (hμd z₀).mfderiv]
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, mfld_simps]
    rfl
  set G : ℂ → ℂ := fun w => Λ (mu F s (χ.symm w)) with hGdef
  have hG : ContDiffAt ℂ ω G (χ z₀) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (3 * g + n - 3 + 1) => ℂ)
      k).contDiff.contDiffAt.comp (χ z₀) hH
  have hGd : HasDerivAt G (D 1 k) (χ z₀) := by
    have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (3 * g + n - 3 + 1) => ℂ)
      k).hasFDerivAt.comp (χ z₀) (hH.differentiableAt le_top).hasFDerivAt
    rw [hDH]
    exact h1.hasDerivAt
  have hfd := hGd.hasFDerivAt_equiv hk
  set P := hG.toPartialHomeomorph G hfd le_top with hP
  have hPG : ∀ w, P w = G w := fun w => rfl
  have hPs : χ z₀ ∈ P.source := hG.mem_toPartialHomeomorph_source hfd le_top
  have hPi : ContDiffAt ℂ ω P.symm (G (χ z₀)) := hG.to_localInverse hfd le_top
  have hΛh : ContMDiffAt 𝓘(ℂ, EM) 𝓘(ℂ, ℂ) ω (fun m => Λ (h m)) m₀ :=
    (hΛ.contMDiffAt (κ.open_source.mem_nhds (hz₀ ▸ hq0))).comp m₀ hh
  have hval : Λ (h m₀) = G (χ z₀) := by
    show Λ (h m₀) = Λ (mu F s (χ.symm (χ z₀)))
    rw [hleft, hz₀]
  have hPv : P.symm (G (χ z₀)) = χ z₀ := by
    rw [← hPG]
    exact P.left_inv hPs
  refine ⟨fun m => χ.symm (P.symm (Λ (h m))), ?_, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω P.symm (Λ (h m₀)) := by
      rw [hval]
      exact hPi.contMDiffAt
    have h2 := h1.comp m₀ hΛh
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm (P.symm (Λ (h m₀))) := by
      rw [hval, hPv]
      exact hsymm
    exact h3.comp m₀ h2
  · set O : Set (F.obj s).val.curve.N := χ.source ∩ χ ⁻¹' P.source with hO
    have hOo : IsOpen O := χ.isOpen_inter_preimage P.open_source
    have hz₀O : z₀ ∈ O := ⟨mem_chart_source ℂ z₀, hPs⟩
    have hK : IsClosed (mu F s '' Oᶜ) :=
      (hOo.isClosed_compl.isCompact.image (contMDiff_mu F s).continuous).isClosed
    have hnot : h m₀ ∉ mu F s '' Oᶜ := by
      rintro ⟨z, hz, e⟩
      have e' : z₀ = z := mu_smooth_unique F s (by rw [hz₀]; exact hsm) (hz₀.trans e.symm)
      exact hz (e' ▸ hz₀O)
    have hev : ∀ᶠ m in 𝓝 m₀, h m ∉ mu F s '' Oᶜ :=
      hh.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hnot)
    filter_upwards [hev, hfib] with m hm hmf
    obtain ⟨z, hz⟩ := mu_surj F s hmf
    have hzO : z ∈ O := by
      by_contra hc
      exact hm ⟨z, hc, hz⟩
    have hGz : G (χ z) = Λ (h m) := by
      show Λ (mu F s (χ.symm (χ z))) = Λ (h m)
      rw [χ.left_inv hzO.1, hz]
    have e : P.symm (Λ (h m)) = χ z := by
      rw [← hGz, ← hPG]
      exact P.left_inv hzO.2
    show mu F s (χ.symm (P.symm (Λ (h m)))) = h m
    rw [e, χ.left_inv hzO.1, hz]

/-! ### Sections and node coordinates -/

theorem surjective_real_iff {E F' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F' N] (f : M → N) (x : M)
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F') f x) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') f x) ↔
      Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F') f x) := by
  rw [(hasMFDerivAt_real h).mfderiv]
  rfl

/-- A product chart at a smooth point. -/
theorem exists_disc (b : F.B) {p : F.T} (hp : F.F.proj p = b) (hs : p ∈ Sm F) :
    ∃ Φ : PartialHomeomorph F.T (BaseModel g n × ℂ), p ∈ Φ.source ∧
      Φ p = (chartAt (BaseModel g n) b b, 0) ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω Φ Φ.source ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, F.F.proj x ∈ (chartAt (BaseModel g n) b).source ∧
        (Φ x).1 = chartAt (BaseModel g n) b (F.F.proj x)) := by
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  letI : IsManifold 𝓘(ℂ, BaseModel g n) ω F.B := F.analyticB
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p) :=
    (surjective_real_iff (E := TotalModel g n) (F' := BaseModel g n) F.F.proj p
      (F.hol.mdifferentiableAt le_top)).1 hs
  obtain ⟨Φ, δ, -, h1, h2, h3, h4, h5, -⟩ :=
    Smooth.KSFamily.Openness.exists_point_chart F b p hp hsurj
  refine ⟨Φ, h1, Prod.ext ?_ h2, h3, h4, h5⟩
  rw [(h5 p h1).2, hp]

theorem disc_proj {b : F.B} {Φ : PartialHomeomorph F.T (BaseModel g n × ℂ)}
    (hover : ∀ x ∈ Φ.source, F.F.proj x ∈ (chartAt (BaseModel g n) b).source ∧
      (Φ x).1 = chartAt (BaseModel g n) b (F.F.proj x))
    {s : F.B} (hs : s ∈ (chartAt (BaseModel g n) b).source) {w : ℂ}
    (h : (chartAt (BaseModel g n) b s, w) ∈ Φ.target) :
    F.F.proj (Φ.symm (chartAt (BaseModel g n) b s, w)) = s := by
  have h1 := hover _ (Φ.map_target h)
  refine (chartAt (BaseModel g n) b).injOn h1.1 hs ?_
  rw [← h1.2, Φ.right_inv h]

/-- Node coordinates, with the base point sent to the origin. -/
theorem exists_node (b : F.B) {p : F.T} (hp : F.F.proj p = b) (hn : p ∉ Sm F) :
    ∃ (m : ℕ) (α : PartialHomeomorph F.T (ℂ × ℂ × (Fin m → ℂ)))
      (β : PartialHomeomorph F.B (ℂ × (Fin m → ℂ))),
      p ∈ α.source ∧ α p = 0 ∧ b ∈ β.source ∧ β b = 0 ∧
      ∀ y ∈ α.source, F.F.proj y ∈ β.source ∧
        β (F.F.proj y) = ((α y).1 * (α y).2.1, (α y).2.2) := by
  obtain ⟨m, α, β, h1, h2, h3, -, -, -, -, h4⟩ := F.geom.nodes p hn
  refine ⟨m, α, β, h1, h2, hp ▸ h3 h1, ?_, fun y hy => ⟨h3 hy, h4 y hy⟩⟩
  rw [← hp, h4 p h1, h2]
  simp

/-- The points of the neck in the fibre over `s` are the image of the model neck. -/
theorem neck_eq {m : ℕ} {α : PartialHomeomorph F.T (ℂ × ℂ × (Fin m → ℂ))}
    {β : PartialHomeomorph F.B (ℂ × (Fin m → ℂ))}
    (hform : ∀ y ∈ α.source, F.F.proj y ∈ β.source ∧
      β (F.F.proj y) = ((α y).1 * (α y).2.1, (α y).2.2))
    {δ ε : ℝ} (hball : ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ ⊆ α.target) (hεδ : ε ≤ δ) {s : F.B}
    (hs : s ∈ β.source) (h2 : ‖(β s).2‖ < δ) :
    {y | y ∈ α.source ∧ ‖(α y).1‖ < ε ∧ ‖(α y).2.1‖ < ε ∧ F.F.proj y = s} =
      (fun q : ℂ × ℂ => α.symm (q.1, q.2, (β s).2)) ''
        {q : ℂ × ℂ | ‖q.1‖ < ε ∧ ‖q.2‖ < ε ∧ q.1 * q.2 = (β s).1} ∧
    ∀ q : ℂ × ℂ, ‖q.1‖ < ε → ‖q.2‖ < ε → (q.1, q.2, (β s).2) ∈ α.target := by
  have htar : ∀ q : ℂ × ℂ, ‖q.1‖ < ε → ‖q.2‖ < ε → (q.1, q.2, (β s).2) ∈ α.target := by
    intro q hq1 hq2
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [Prod.norm_def, Prod.norm_def]
    exact max_lt (lt_of_lt_of_le hq1 hεδ) (max_lt (lt_of_lt_of_le hq2 hεδ) h2)
  refine ⟨?_, htar⟩
  ext y
  constructor
  · rintro ⟨hy, h1, h3, hys⟩
    have hf := (hform y hy).2
    rw [hys] at hf
    refine ⟨((α y).1, (α y).2.1), ⟨h1, h3, (congrArg Prod.fst hf).symm⟩, ?_⟩
    have h22 : (β s).2 = (α y).2.2 := by rw [hf]
    have e : (((α y).1, (α y).2.1).1, ((α y).1, (α y).2.1).2, (β s).2) = α y :=
      Prod.ext rfl (Prod.ext rfl h22)
    show α.symm _ = y
    rw [e, α.left_inv hy]
  · rintro ⟨q, ⟨hq1, hq2, hq⟩, rfl⟩
    have ht := htar q hq1 hq2
    have hsrc := α.map_target ht
    have hα := α.right_inv ht
    refine ⟨hsrc, by rw [hα]; exact hq1, by rw [hα]; exact hq2, ?_⟩
    have hf := hform _ hsrc
    refine β.injOn hf.1 hs ?_
    rw [hf.2, hα]
    exact Prod.ext hq rfl

/-! ### Sequences of fibres -/

/-- Points `y` of the fibre over `a k` with `k → ∞` and `y → p`. -/
def Lf (a : ℕ → F.B) (p : F.T) : Filter (ℕ × F.T) :=
  (atTop ×ˢ 𝓝 p) ⊓ 𝓟 {z | F.F.proj z.2 = a z.1}

theorem tendsto_Lf {ι : Type*} {l : Filter ι} {a : ℕ → F.B} {p : F.T} (k : ι → ℕ) (y : ι → F.T)
    (hk : Tendsto k l atTop) (hy : Tendsto y l (𝓝 p)) (h : ∀ᶠ t in l, F.F.proj (y t) = a (k t)) :
    Tendsto (fun t => (k t, y t)) l (Lf F a p) :=
  tendsto_inf.2 ⟨hk.prod_mk hy, tendsto_principal.2 h⟩

theorem tendsto_fst_Lf (a : ℕ → F.B) (p : F.T) : Tendsto Prod.fst (Lf F a p) atTop :=
  tendsto_fst.mono_left inf_le_left

theorem tendsto_snd_Lf (a : ℕ → F.B) (p : F.T) : Tendsto Prod.snd (Lf F a p) (𝓝 p) :=
  tendsto_snd.mono_left inf_le_left

theorem eventually_Lf (a : ℕ → F.B) (p : F.T) : ∀ᶠ z in Lf F a p, F.F.proj z.2 = a z.1 :=
  mem_inf_of_right (mem_principal_self _)

theorem eventually_Lf_iff {a : ℕ → F.B} {p : F.T} {P : ℕ × F.T → Prop} (h : ∀ᶠ z in Lf F a p, P z) :
    ∃ U ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ y ∈ U, F.F.proj y = a k → P (k, y) := by
  rw [Lf, eventually_inf_principal] at h
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 h
  refine ⟨{y | pb y}, hpb, ?_⟩
  filter_upwards [hpa] with k hk y hy hys
  exact hP hk hy hys

/-- Every point of the central fibre is a limit of points of nearby fibres. -/
theorem exists_approx (b : F.B) (a : ℕ → F.B) (ha : Tendsto a atTop (𝓝 b)) {p : F.T}
    (hp : F.F.proj p = b) :
    ∃ y : ℕ → F.T, Tendsto y atTop (𝓝 p) ∧ ∀ᶠ k in atTop, F.F.proj (y k) = a k := by
  by_cases hs : p ∈ Sm F
  · obtain ⟨Φ, h1, h2, -, -, h5⟩ := exists_disc F b hp hs
    set e := chartAt (BaseModel g n) b with he
    have hbs : b ∈ e.source := mem_chart_source _ b
    have h0 : (e b, (0 : ℂ)) ∈ Φ.target := h2 ▸ Φ.map_source h1
    have hea : Tendsto (fun k => (e (a k), (0 : ℂ))) atTop (𝓝 (e b, 0)) :=
      ((e.continuousAt hbs).tendsto.comp ha).prod_mk_nhds tendsto_const_nhds
    refine ⟨fun k => Φ.symm (e (a k), 0), ?_, ?_⟩
    · have h3 := (Φ.continuousAt_symm h0).tendsto.comp hea
      rwa [← h2, Φ.left_inv h1] at h3
    · filter_upwards [ha.eventually (e.open_source.mem_nhds hbs),
        hea.eventually (Φ.open_target.mem_nhds h0)] with k hk hk'
      exact disc_proj F h5 hk hk'
  · obtain ⟨m, α, β, h1, h2, h3, h4, h5⟩ := exists_node F b hp hs
    have hr : ∀ t : ℂ, ∃ r : ℂ, r ^ 2 = t := fun t => IsAlgClosed.exists_pow_nat_eq t two_pos
    choose r hr using hr
    have hβ : Tendsto (fun k => β (a k)) atTop (𝓝 0) := by
      rw [← h4]
      exact (β.continuousAt h3).tendsto.comp ha
    have hrt : Tendsto (fun k => r (β (a k)).1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h6 : Tendsto (fun k => Real.sqrt ‖(β (a k)).1‖) atTop (𝓝 0) := by
        have h7 := hβ.fst_nhds.norm
        simp only [Prod.fst_zero, norm_zero] at h7
        have h8 := h7.sqrt
        rwa [Real.sqrt_zero] at h8
      refine h6.congr fun k => ?_
      rw [← hr (β (a k)).1, norm_pow, Real.sqrt_sq (norm_nonneg _), hr]
    set v : ℕ → ℂ × ℂ × (Fin m → ℂ) := fun k => (r (β (a k)).1, r (β (a k)).1, (β (a k)).2)
      with hv
    have hvt : Tendsto v atTop (𝓝 0) := by
      have h6 := hrt.prod_mk_nhds (hrt.prod_mk_nhds hβ.snd_nhds)
      exact h6
    have h0 : (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ α.target := h2 ▸ α.map_source h1
    refine ⟨fun k => α.symm (v k), ?_, ?_⟩
    · have h6 := (α.continuousAt_symm h0).tendsto.comp hvt
      rwa [← h2, α.left_inv h1] at h6
    · filter_upwards [ha.eventually (β.open_source.mem_nhds h3),
        hvt.eventually (α.open_target.mem_nhds h0)] with k hk hk'
      have hsrc := α.map_target hk'
      have hf := h5 _ hsrc
      refine β.injOn hf.1 hk ?_
      rw [hf.2, α.right_inv hk']
      refine Prod.ext ?_ rfl
      show r (β (a k)).1 * r (β (a k)).1 = (β (a k)).1
      rw [← sq, hr]

theorem neBot_Lf (b : F.B) (a : ℕ → F.B) (ha : Tendsto a atTop (𝓝 b)) {p : F.T}
    (hp : F.F.proj p = b) : (Lf F a p).NeBot := by
  obtain ⟨y, hy, hyf⟩ := exists_approx F b a ha hp
  exact (tendsto_Lf F (fun k => k) y tendsto_id hy hyf).neBot

theorem countablyGenerated_Lf (a : ℕ → F.B) (p : F.T) [FirstCountableTopology F.T] :
    (Lf F a p).IsCountablyGenerated := by
  unfold Lf
  infer_instance

theorem firstCountable_of_charted (H M : Type*) [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [FirstCountableTopology H] : FirstCountableTopology M := by
  refine ⟨fun x => ?_⟩
  rw [← (chartAt H x).symm_map_nhds_eq (mem_chart_source H x)]
  infer_instance

/-- Convergence along full sequences implies convergence along subsequences. -/
theorem tendsto_of_full (b : F.B) (a : ℕ → F.B) (ha : Tendsto a atTop (𝓝 b))
    (S : ℕ → F.T → F.T) {p q : F.T} (hp : F.F.proj p = b)
    (hfull : ∀ y : ℕ → F.T, (∀ j, F.F.proj (y j) = a j) → Tendsto y atTop (𝓝 p) →
      Tendsto (fun j => S j (y j)) atTop (𝓝 q)) :
    Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a p) (𝓝 q) := by
  classical
  haveI : FirstCountableTopology F.T := firstCountable_of_charted (TotalModel g n) F.T
  haveI := countablyGenerated_Lf F a p
  obtain ⟨y0, hy0, hy0f⟩ := exists_approx F b a ha hp
  have hne : ∀ j, ∃ y, F.F.proj y = a j := by
    intro j
    obtain ⟨c⟩ := (F.obj (a j)).val.curve.connected.toNonempty
    exact ⟨(F.realise (a j) c).val, (F.realise (a j) c).property⟩
  choose anyf hany using hne
  set s : ℕ → F.T := fun j => if F.F.proj (y0 j) = a j then y0 j else anyf j with hs
  have hsf : ∀ j, F.F.proj (s j) = a j := by
    intro j
    by_cases h : F.F.proj (y0 j) = a j
    · rw [hs]; simp only [if_pos h]; exact h
    · rw [hs]; simp only [if_neg h]; exact hany j
  have hsp : Tendsto s atTop (𝓝 p) := hy0.congr' (hy0f.mono fun j hj => (if_pos hj).symm)
  rw [_root_.tendsto_nhds]
  intro O hO hqO
  by_contra h
  have h' : (Lf F a p ⊓ 𝓟 {z | S z.1 z.2 ∉ O}).NeBot :=
    frequently_mem_iff_neBot.1 (not_eventually.1 h)
  obtain ⟨u, hu⟩ := exists_seq_tendsto (Lf F a p ⊓ 𝓟 {z | S z.1 z.2 ∉ O})
  have hu1 : Tendsto u atTop (Lf F a p) := hu.mono_right inf_le_left
  have hu2 : ∀ᶠ m in atTop, S (u m).1 (u m).2 ∉ O :=
    tendsto_principal.1 (hu.mono_right inf_le_right)
  obtain ⟨ψ, hψ, hψk⟩ := strictMono_subseq_of_tendsto_atTop ((tendsto_fst_Lf F a p).comp hu1)
  set k : ℕ → ℕ := fun m => (u (ψ m)).1 with hk
  set y : ℕ → F.T := fun m => (u (ψ m)).2 with hy
  have hkm : StrictMono k := hψk
  have huψ : Tendsto (fun m => u (ψ m)) atTop (Lf F a p) := hu1.comp hψ.tendsto_atTop
  have hyp : Tendsto y atTop (𝓝 p) := (tendsto_snd_Lf F a p).comp huψ
  have hyf : ∀ᶠ m in atTop, F.F.proj (y m) = a (k m) := huψ.eventually (eventually_Lf F a p)
  set Y : ℕ → F.T := fun j =>
    if h : ∃ m, k m = j ∧ F.F.proj (y m) = a j then y h.choose else s j with hY
  have hYf : ∀ j, F.F.proj (Y j) = a j := by
    intro j
    by_cases h : ∃ m, k m = j ∧ F.F.proj (y m) = a j
    · rw [hY]; simp only [dif_pos h]; exact h.choose_spec.2
    · rw [hY]; simp only [dif_neg h]; exact hsf j
  have hYp : Tendsto Y atTop (𝓝 p) := by
    rw [_root_.tendsto_nhds]
    intro V hV hpV
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hyp.eventually (hV.mem_nhds hpV))
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hsp.eventually (hV.mem_nhds hpV))
    refine mem_atTop_sets.2 ⟨max J (k M), fun j hj => ?_⟩
    show Y j ∈ V
    by_cases h : ∃ m, k m = j ∧ F.F.proj (y m) = a j
    · have e : Y j = y h.choose := dif_pos h
      rw [e]
      refine hM _ (hkm.le_iff_le.1 ?_)
      rw [h.choose_spec.1]
      exact le_trans (le_max_right _ _) hj
    · have e : Y j = s j := dif_neg h
      rw [e]
      exact hJ j (le_trans (le_max_left _ _) hj)
  have h1 := (hfull Y hYf hYp).comp hkm.tendsto_atTop
  have h2 := h1.eventually (hO.mem_nhds hqO)
  obtain ⟨m, hm1, hm2, hm3⟩ := (h2.and (hyf.and (hψ.tendsto_atTop.eventually hu2))).exists
  have hex : ∃ m', k m' = k m ∧ F.F.proj (y m') = a (k m) := ⟨m, rfl, hm2⟩
  have e : Y (k m) = y m := by
    have e1 : Y (k m) = y hex.choose := dif_pos hex
    rw [e1, hkm.injective hex.choose_spec.1]
  have hm1' : S (k m) (Y (k m)) ∈ O := hm1
  rw [e] at hm1'
  exact hm3 hm1'

/-! ### Limits of fibre maps -/

/-- Maps from the fibres over `a k` to the fibres over `c k`, holomorphic on normalizations. -/
structure Fam (a c : ℕ → F.B) (S : ℕ → F.T → F.T) : Prop where
  proj : ∀ k y, F.F.proj y = a k → F.F.proj (S k y) = c k
  cont : ∀ k, ContinuousOn (S k) (F.F.proj ⁻¹' {a k})
  holo : ∀ k, ∃ L : (F.obj (a k)).val.curve.N → (F.obj (c k)).val.curve.N,
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω L ∧ ∀ z, S k (mu F (a k) z) = mu F (c k) (L z)

/-- `S` converges to `f` at the smooth points of the fibre over `b`. -/
def Good (b : F.B) (a : ℕ → F.B) (S : ℕ → F.T → F.T) (f : F.T → F.T) : Prop :=
  ∀ p, F.F.proj p = b → p ∈ Sm F → F.F.proj (f p) = b ∧ f p ∈ Sm F ∧
    Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a p) (𝓝 (f p))

theorem good_continuous {b : F.B} {a : ℕ → F.B} (ha : Tendsto a atTop (𝓝 b))
    {S : ℕ → F.T → F.T} {f : F.T → F.T} (hf : Good F b a S f) {p : F.T} (hp : F.F.proj p = b)
    (hs : p ∈ Sm F) {U : Set F.T} (hU : U ∈ 𝓝 (f p)) :
    ∀ᶠ p' in 𝓝 p, F.F.proj p' = b → p' ∈ Sm F → f p' ∈ U := by
  letI := F.geom.total_hausdorff
  haveI : LocallyCompactSpace F.T := ChartedSpace.locallyCompactSpace (TotalModel g n) F.T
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
theorem holo_limit {b : F.B} {a c : ℕ → F.B} (ha : Tendsto a atTop (𝓝 b))
    {S : ℕ → F.T → F.T} (hS : Fam F a c S) {f : F.T → F.T} (hf : Good F b a S f)
    (Ft : (F.obj b).val.curve.N → (F.obj b).val.curve.N)
    (hFt : ∀ z, mu F b z ∈ Sm F → mu F b (Ft z) = f (mu F b z))
    (z₀ : (F.obj b).val.curve.N) (hz₀ : mu F b z₀ ∈ Sm F) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Ft z₀ := by
  letI := F.geom.total_hausdorff
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  set p : F.T := mu F b z₀ with hpdef
  have hp : F.F.proj p = b := proj_mu F b z₀
  obtain ⟨hqb, hqs, -⟩ := hf p hp hz₀
  set q : F.T := f p with hqdef
  obtain ⟨Φ, hΦs, hΦp, hΦh, hΦi, hΦo⟩ := exists_disc F b hp hz₀
  obtain ⟨Φ', hΦ's, hΦ'p, hΦ'h, hΦ'i, hΦ'o⟩ := exists_disc F b hqb hqs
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
    have h3 := good_continuous F ha hf hp hz₀ (Φ'.open_source.mem_nhds hΦ's)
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
    have hmu : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => mu F (c k) (L (ℓ w))) w₁ :=
      (contMDiff_mu F (c k) _).comp w₁ ((hL _).comp w₁ hℓ)
    have heq : (fun w => S k (Φ.symm (e (a k), w))) =ᶠ[𝓝 w₁] fun w => mu F (c k) (L (ℓ w)) := by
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
  have h0' : (e b, G 0) ∈ Φ'.target := by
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
  have ht : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun z => Φ'.symm (e b, G (u z))) z₀ := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun z => (e b, G (u z))) z₀ :=
      contMDiffAt_const.prod_mk_space hGu
    have h2 : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ'.symm
        (e b, G (u z₀)) := by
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
  have hval : ∀ᶠ z in 𝓝 z₀, f (mu F b z) = Φ'.symm (e b, G (u z)) ∧ mu F b z ∈ Sm F := by
    filter_upwards [hnear] with z hz
    have hD : Φ.symm (e b, u z) = mu F b z := by
      have h1 : Φ (mu F b z) = (e b, u z) := by
        refine Prod.ext ?_ rfl
        rw [(hΦo _ hz.1).2, proj_mu]
      rw [← h1, Φ.left_inv hz.1]
    have hsrc := (hr (u z) hz.2.2).2.2
    rw [hD] at hsrc
    have h2 : Φ' (f (mu F b z)) = (e b, G (u z)) := by
      refine Prod.ext ?_ ?_
      · rw [(hΦ'o _ hsrc).2, (hf _ (proj_mu F b z) hz.2.1).1]
      · show _ = (Φ' (f (Φ.symm (e b, u z)))).2
        rw [hD]
    exact ⟨by rw [← h2, Φ'.left_inv hsrc], hz.2.1⟩
  have htfib : ∀ᶠ z in 𝓝 z₀, F.F.proj (Φ'.symm (e b, G (u z))) = b := by
    filter_upwards [hval] with z hz
    rw [← hz.1]
    exact (hf _ (proj_mu F b z) hz.2).1
  have htsm : Φ'.symm (e b, G (u z₀)) ∈ Sm F := by
    rw [← hval.self_of_nhds.1]
    exact hqs
  obtain ⟨ℓ, hℓ, hℓt⟩ := exists_local_lift F b _ z₀ ht htfib htsm
  refine hℓ.congr_of_eventuallyEq ?_
  filter_upwards [hval, hℓt] with z hz hz'
  have h1 : mu F b (Ft z) = mu F b (ℓ z) := by
    rw [hFt z hz.2, hz.1, hz']
  refine mu_smooth_unique F b ?_ h1
  rw [hFt z hz.2]
  exact (hf _ (proj_mu F b z) hz.2).2.1

/-- The limit of a sequence of isomorphisms, read on the normalization of the central fibre. -/
theorem exists_lift (b : F.B) (a c : ℕ → F.B) (ha : Tendsto a atTop (𝓝 b))
    (hc : Tendsto c atTop (𝓝 b)) (S T : ℕ → F.T → F.T) (hS : Fam F a c S) (hT : Fam F c a T)
    (hTS : ∀ k y, F.F.proj y = a k → T k (S k y) = y)
    (hST : ∀ k y, F.F.proj y = c k → S k (T k y) = y)
    (f f' : F.T → F.T) (hf : Good F b a S f) (hf' : Good F b c T f') :
    ∃ Φ : (F.obj b).val.curve.N → (F.obj b).val.curve.N, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ ∧
      ∀ z, Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a (mu F b z)) (𝓝 (mu F b (Φ z))) := by
  classical
  letI := F.geom.total_hausdorff
  letI := F.geom.base_hausdorff
  set N := (F.obj b).val.curve.N with hN
  set B : Set N := (F.obj b).val.curve.branchPoints with hBdef
  have hB : B.Finite := finite_branch F b
  have hBiff : ∀ z : N, z ∉ B ↔ mu F b z ∈ Sm F := by
    intro z
    rw [hBdef, mem_branch_iff, not_not]
  -- the two limits are inverse to each other on smooth points
  have inv : ∀ (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → ∀ (S T : ℕ → F.T → F.T), Fam F a c S →
      (∀ k y, F.F.proj y = a k → T k (S k y) = y) → ∀ (f f' : F.T → F.T), Good F b a S f →
      Good F b c T f' → ∀ p, F.F.proj p = b → p ∈ Sm F → f' (f p) = p := by
    intro a c ha S T hS hTS f f' hf hf' p hp hs
    have := neBot_Lf F b a ha hp
    obtain ⟨h1, h2, h3⟩ := hf p hp hs
    have hm : Tendsto (fun z : ℕ × F.T => (z.1, S z.1 z.2)) (Lf F a p) (Lf F c (f p)) := by
      refine tendsto_Lf F _ _ (tendsto_fst_Lf F a p) h3 ?_
      filter_upwards [eventually_Lf F a p] with z hz
      exact hS.proj _ _ hz
    have h4 := (hf' _ h1 h2).2.2.comp hm
    have h5 : Tendsto (fun z : ℕ × F.T => T z.1 (S z.1 z.2)) (Lf F a p) (𝓝 p) := by
      refine (tendsto_snd_Lf F a p).congr' ?_
      filter_upwards [eventually_Lf F a p] with z hz
      exact (hTS _ _ hz).symm
    exact tendsto_nhds_unique h4 h5
  have mk : ∀ (f : F.T → F.T), (∀ p, F.F.proj p = b → p ∈ Sm F → F.F.proj (f p) = b) →
      ∃ Ft : N → N, ∀ z, mu F b z ∈ Sm F → mu F b (Ft z) = f (mu F b z) := by
    intro f h
    have hx : ∀ z : N, ∃ w : N, mu F b z ∈ Sm F → mu F b w = f (mu F b z) := by
      intro z
      by_cases hz : mu F b z ∈ Sm F
      · obtain ⟨w, hw⟩ := mu_surj F b (h _ (proj_mu F b z) hz)
        exact ⟨w, fun _ => hw⟩
      · exact ⟨z, fun h => absurd h hz⟩
    choose Ft hFt using hx
    exact ⟨Ft, hFt⟩
  obtain ⟨Ft, hFt⟩ := mk f fun p hp hs => (hf p hp hs).1
  obtain ⟨Gt, hGt⟩ := mk f' fun p hp hs => (hf' p hp hs).1
  have hFs : ∀ z ∉ B, Ft z ∉ B := by
    intro z hz
    rw [hBiff] at hz ⊢
    rw [hFt z hz]
    exact (hf _ (proj_mu F b z) hz).2.1
  have hGs : ∀ z ∉ B, Gt z ∉ B := by
    intro z hz
    rw [hBiff] at hz ⊢
    rw [hGt z hz]
    exact (hf' _ (proj_mu F b z) hz).2.1
  have hGF : ∀ z ∉ B, Gt (Ft z) = z := by
    intro z hz
    have hzs := (hBiff z).1 hz
    have hFzs := (hBiff _).1 (hFs z hz)
    have h1 : mu F b (Gt (Ft z)) = mu F b z := by
      rw [hGt _ hFzs, hFt z hzs]
      exact inv a c ha S T hS hTS f f' hf hf' _ (proj_mu F b z) hzs
    exact mu_smooth_unique F b ((hBiff _).1 (hGs _ (hFs z hz))) h1
  have hFG : ∀ z ∉ B, Ft (Gt z) = z := by
    intro z hz
    have hzs := (hBiff z).1 hz
    have hGzs := (hBiff _).1 (hGs z hz)
    have h1 : mu F b (Ft (Gt z)) = mu F b z := by
      rw [hFt _ hGzs, hGt z hzs]
      exact inv c a hc T S hT hST f' f hf' hf _ (proj_mu F b z) hzs
    exact mu_smooth_unique F b ((hBiff _).1 (hFs _ (hGs z hz))) h1
  have hFth : ∀ z ∉ B, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Ft z := fun z hz =>
    holo_limit F ha hS hf Ft hFt z ((hBiff z).1 hz)
  have hGth : ∀ z ∉ B, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Gt z := fun z hz =>
    holo_limit F hc hT hf' Gt hGt z ((hBiff z).1 hz)
  obtain ⟨Φ, hΦh, hΦ⟩ := exists_extension hB Ft Gt hFth (fun z hz => (hGth z hz).continuousAt)
    hGs hGF
  obtain ⟨Ψ, hΨh, hΨ⟩ := exists_extension hB Gt Ft hGth (fun z hz => (hFth z hz).continuousAt)
    hFs hFG
  have hΨΦ : ∀ z, Ψ (Φ z) = z := by
    have h : (fun z => Ψ (Φ z)) = id := by
      refine Continuous.ext_on (dense_compl_finite hB) (hΨh.continuous.comp hΦh.continuous)
        continuous_id fun z hz => ?_
      show Ψ (Φ z) = z
      rw [hΦ z hz, hΨ _ (hFs z hz), hGF z hz]
    exact fun z => congrFun h z
  have hΦB : ∀ z ∈ B, Φ z ∈ B := by
    intro z hz
    by_contra h
    have h1 := hΨΦ z
    rw [hΨ _ h] at h1
    exact hGs _ h (h1.symm ▸ hz)
  refine ⟨Φ, hΦh, fun z₁ => ?_⟩
  by_cases hz₁ : z₁ ∉ B
  · have hs := (hBiff z₁).1 hz₁
    rw [hΦ z₁ hz₁, hFt z₁ hs]
    exact (hf _ (proj_mu F b z₁) hs).2.2
  rw [not_not] at hz₁
  set p : F.T := mu F b z₁ with hpdef
  have hp : F.F.proj p = b := proj_mu F b z₁
  have hpn : p ∉ Sm F := fun h => (hBiff z₁).2 h hz₁
  set Q : Set F.T := mu F b '' B with hQ
  have hQf : Q.Finite := hB.image _
  set q₁ : F.T := mu F b (Φ z₁) with hq₁
  have hq₁Q : q₁ ∈ Q := mem_image_of_mem _ (hΦB _ hz₁)
  -- limit points of the images of points tending to the node are nodes
  have claim : ∀ O : Set F.T, IsOpen O → Q ⊆ O →
      ∀ᶠ z in Lf F a p, S z.1 z.2 ∈ O := by
    intro O hO hQO
    by_contra h
    set Gf := Lf F a p ⊓ 𝓟 {z | S z.1 z.2 ∉ O} with hGf
    have : Gf.NeBot := frequently_mem_iff_neBot.1 (not_eventually.1 h)
    have hle : Gf ≤ Lf F a p := inf_le_left
    have hout : ∀ᶠ z in Gf, S z.1 z.2 ∉ O := mem_inf_of_right (mem_principal_self _)
    obtain ⟨K, hK, hKb⟩ : ∃ K : Set F.B, IsCompact K ∧ K ∈ 𝓝 b := by
      haveI : LocallyCompactSpace F.B := ChartedSpace.locallyCompactSpace (BaseModel g n) F.B
      exact exists_compact_mem_nhds b
    have hcG : Tendsto (fun z : ℕ × F.T => F.F.proj (S z.1 z.2)) Gf (𝓝 b) := by
      refine (hc.comp ((tendsto_fst_Lf F a p).mono_left hle)).congr' ?_
      filter_upwards [(eventually_Lf F a p).filter_mono hle] with z hz
      exact (hS.proj _ _ hz).symm
    have hmem : ∀ᶠ z in Gf, S z.1 z.2 ∈ F.F.proj ⁻¹' K ∩ Oᶜ :=
      (hcG.eventually hKb).and hout
    have hcomp : IsCompact (F.F.proj ⁻¹' K ∩ Oᶜ) :=
      (F.proper K hK).inter_right hO.isClosed_compl
    obtain ⟨y, hy, hcl⟩ := exists_clusterPt_frequently hcomp hmem.frequently
    obtain ⟨u, hu, huy⟩ := (mapClusterPt_iff_ultrafilter).1 hcl
    have huL : (u : Filter (ℕ × F.T)) ≤ Lf F a p := hu.trans hle
    have hyb : F.F.proj y = b := by
      have h1 := (F.F.proj_continuous.tendsto y).comp huy
      exact tendsto_nhds_unique h1 (hcG.mono_left hu)
    have hyQ : y ∈ Q := by
      by_cases hys : y ∈ Sm F
      · have hm : Tendsto (fun z : ℕ × F.T => (z.1, S z.1 z.2)) (u : Filter (ℕ × F.T))
            (Lf F c y) := by
          refine tendsto_Lf F _ _ ((tendsto_fst_Lf F a p).mono_left huL) huy ?_
          filter_upwards [(eventually_Lf F a p).filter_mono huL] with z hz
          exact hS.proj _ _ hz
        have h4 := (hf' y hyb hys).2.2.comp hm
        have h5 : Tendsto (fun z : ℕ × F.T => T z.1 (S z.1 z.2)) (u : Filter (ℕ × F.T)) (𝓝 p) := by
          refine ((tendsto_snd_Lf F a p).mono_left huL).congr' ?_
          filter_upwards [(eventually_Lf F a p).filter_mono huL] with z hz
          exact (hTS _ _ hz).symm
        have e : f' y = p := tendsto_nhds_unique h4 h5
        exact absurd (e ▸ (hf' y hyb hys).2.1) hpn
      · obtain ⟨w, hw⟩ := mu_surj F b hyb
        refine ⟨w, ?_, hw⟩
        exact mem_branch F b (by rw [hw]; exact hys)
    exact hy.2 (hQO hyQ)
  rw [_root_.tendsto_nhds]
  intro s hso hqs
  obtain ⟨W, hW, hWd⟩ := hQf.t2_separation
  set W' : F.T → Set F.T := fun q => if q = q₁ then W q ∩ s else W q with hW'
  have hW'o : ∀ q, IsOpen (W' q) := by
    intro q
    by_cases h : q = q₁
    · simp only [hW', if_pos h]; exact (hW q).2.inter hso
    · simp only [hW', if_neg h]; exact (hW q).2
  have hW'W : ∀ q, W' q ⊆ W q := by
    intro q
    by_cases h : q = q₁
    · simp only [hW', if_pos h]; exact inter_subset_left
    · simp only [hW', if_neg h]; exact subset_rfl
  have hW'm : ∀ q ∈ Q, q ∈ W' q := by
    intro q _
    by_cases h : q = q₁
    · simp only [hW', if_pos h]; exact ⟨(hW q).1, h ▸ hqs⟩
    · simp only [hW', if_neg h]; exact (hW q).1
  have hq₁s : W' q₁ ⊆ s := by
    simp only [hW', if_pos rfl]; exact inter_subset_right
  set O : Set F.T := ⋃ q ∈ Q, W' q with hOdef
  have hOo : IsOpen O := isOpen_biUnion fun q _ => hW'o q
  have hQO : Q ⊆ O := fun q hq => mem_biUnion hq (hW'm q hq)
  obtain ⟨U, hU, hev⟩ := eventually_Lf_iff F (claim O hOo hQO)
  obtain ⟨m, α, β, hpα, hαp, hbβ, hβb, hform⟩ := exists_node F b hp hpn
  have h0 : (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ α.target := hαp ▸ α.map_source hpα
  have h0U : α.target ∩ α.symm ⁻¹' interior U ∈ 𝓝 (0 : ℂ × ℂ × (Fin m → ℂ)) := by
    refine inter_mem (α.open_target.mem_nhds h0)
      ((α.continuousAt_symm h0).preimage_mem_nhds ?_)
    rw [← hαp, α.left_inv hpα]
    exact interior_mem_nhds.2 hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 h0U
  set ε : ℝ := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : ε ≤ δ := by rw [hεdef]; linarith
  set Nk : ℕ → Set F.T := fun k =>
    {y | y ∈ α.source ∧ ‖(α y).1‖ < ε ∧ ‖(α y).2.1‖ < ε ∧ F.F.proj y = a k} with hNk
  have hsmall : ∀ᶠ k in atTop, a k ∈ β.source ∧ ‖(β (a k)).2‖ < δ := by
    have hβ : Tendsto (fun k => β (a k)) atTop (𝓝 0) := by
      rw [← hβb]
      exact (β.continuousAt hbβ).tendsto.comp ha
    have h2 := hβ.snd_nhds.norm
    simp only [Prod.snd_zero, norm_zero] at h2
    exact (ha.eventually (β.open_source.mem_nhds hbβ)).and (h2.eventually (gt_mem_nhds hδ))
  -- a point of the smooth part near `z₁`
  have hmeet : ∀ᶠ k in atTop, ∃ y ∈ Nk k, S k y ∈ W' q₁ := by
    have := neBot_punctured z₁
    have h1 : ∀ᶠ z in 𝓝[≠] z₁, z ∉ B := by
      have h2 : ((B \ {z₁})ᶜ : Set N) ∈ 𝓝 z₁ :=
        (hB.subset diff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with w hw hne hwB
      exact hw ⟨hwB, hne⟩
    set V : Set F.T := α.source ∩ α ⁻¹' {v | ‖v.1‖ < ε ∧ ‖v.2.1‖ < ε} with hV
    have hVo : IsOpen V := α.isOpen_inter_preimage
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.fst.norm continuous_const))
    have hpV : p ∈ V := by
      refine ⟨hpα, ?_⟩
      show ‖(α p).1‖ < ε ∧ ‖(α p).2.1‖ < ε
      rw [hαp]
      simpa using hε
    have h2 : ∀ᶠ z in 𝓝 z₁, mu F b z ∈ V :=
      (contMDiff_mu F b).continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV)
    have h3 : ∀ᶠ z in 𝓝 z₁, mu F b (Φ z) ∈ W' q₁ :=
      ((contMDiff_mu F b).continuous.comp hΦh.continuous).continuousAt.preimage_mem_nhds
        ((hW'o q₁).mem_nhds (hW'm q₁ hq₁Q))
    obtain ⟨z, hzB, hzV, hzW⟩ :=
      (h1.and (nhdsWithin_le_nhds (h2.and h3))).exists
    have hzs := (hBiff z).1 hzB
    have hfz : f (mu F b z) ∈ W' q₁ := by
      rw [← hFt z hzs, ← hΦ z hzB]
      exact hzW
    obtain ⟨y, hy, hyf⟩ := exists_approx F b a ha (proj_mu F b z)
    have hyL := tendsto_Lf F (fun k => k) y tendsto_id hy hyf
    have h4 := (hf _ (proj_mu F b z) hzs).2.2.comp hyL
    filter_upwards [hyf, hy.eventually (hVo.mem_nhds hzV),
      h4.eventually ((hW'o q₁).mem_nhds hfz)] with k hk1 hk2 hk3
    exact ⟨y k, ⟨hk2.1, hk2.2.1, hk2.2.2, hk1⟩, hk3⟩
  have hneck : ∀ᶠ k in atTop, ∀ y ∈ Nk k, S k y ∈ W' q₁ := by
    filter_upwards [hsmall, hev, hmeet] with k hk hkU hkm
    have hball : ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ ⊆ α.target := fun v hv => (hδU hv).1
    obtain ⟨heq, htar⟩ := neck_eq F hform hball hεδ hk.1 hk.2
    have hpre : IsPreconnected (Nk k) := by
      rw [show Nk k = _ from heq]
      refine (isPreconnected_neck hε _).image _ fun q hq => ?_
      have hc : ContinuousAt (fun q : ℂ × ℂ => (q.1, q.2, (β (a k)).2)) q :=
        continuous_fst.continuousAt.prod (continuous_snd.continuousAt.prod continuousAt_const)
      have h2 : ContinuousAt (fun q : ℂ × ℂ => α.symm (q.1, q.2, (β (a k)).2)) q :=
        Filter.Tendsto.comp (α.continuousAt_symm (htar q hq.1 hq.2.1)) hc
      exact h2.continuousWithinAt
    have hsubfib : Nk k ⊆ F.F.proj ⁻¹' {a k} := fun y hy => hy.2.2.2
    have himg : IsPreconnected (S k '' Nk k) := hpre.image _ ((hS.cont k).mono hsubfib)
    have hinO : S k '' Nk k ⊆ O := by
      rintro _ ⟨y, hy, rfl⟩
      refine hkU y ?_ hy.2.2.2
      have h1 : α y ∈ ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ := by
        rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
        have h2 : (α y).2.2 = (β (a k)).2 := by
          have h3 := (hform y hy.1).2
          rw [hy.2.2.2] at h3
          exact (congrArg Prod.snd h3).symm
        rw [h2]
        exact max_lt (lt_of_lt_of_le hy.2.1 hεδ) (max_lt (lt_of_lt_of_le hy.2.2.1 hεδ) hk.2)
      have h4 := (hδU h1).2
      rw [mem_preimage, α.left_inv hy.1] at h4
      exact interior_subset h4
    have hsub : S k '' Nk k ⊆ W' q₁ := by
      obtain ⟨y, hy, hyW⟩ := hkm
      refine himg.subset_left_of_subset_union (hW'o q₁)
        (isOpen_biUnion (s := Q \ {q₁}) (f := W') fun q _ => hW'o q) ?_ ?_
        ⟨_, mem_image_of_mem _ hy, hyW⟩
      · refine disjoint_iUnion₂_right.2 fun q hq => ?_
        exact (hWd hq₁Q hq.1 (fun e => hq.2 (mem_singleton_iff.2 e.symm))).mono (hW'W _) (hW'W _)
      · intro t ht
        obtain ⟨q, hqQ, hqt⟩ := mem_iUnion₂.1 (hinO ht)
        by_cases hqq : q = q₁
        · exact Or.inl (hqq ▸ hqt)
        · exact Or.inr (mem_biUnion (show q ∈ Q \ {q₁} from ⟨hqQ, hqq⟩) hqt)
    exact fun y hy => hsub (mem_image_of_mem _ hy)
  show ∀ᶠ z in Lf F a p, S z.1 z.2 ∈ s
  have hnear : ∀ᶠ z in Lf F a p, z.2 ∈ α.source ∧ ‖(α z.2).1‖ < ε ∧ ‖(α z.2).2.1‖ < ε := by
    refine (tendsto_snd_Lf F a p).eventually (p := fun y => y ∈ α.source ∧ ‖(α y).1‖ < ε ∧
      ‖(α y).2.1‖ < ε) ?_
    have h1 : Tendsto α (𝓝 p) (𝓝 0) := by
      rw [← hαp]
      exact α.continuousAt hpα
    have h2 := h1.fst_nhds.norm
    have h3 := h1.snd_nhds.fst_nhds.norm
    simp only [Prod.fst_zero, Prod.snd_zero, norm_zero] at h2 h3
    exact Filter.Eventually.and (α.open_source.mem_nhds hpα)
      ((h2.eventually (gt_mem_nhds hε)).and (h3.eventually (gt_mem_nhds hε)))
  filter_upwards [hnear, (tendsto_fst_Lf F a p).eventually hneck, eventually_Lf F a p]
    with z hz1 hz2 hz3
  exact hq₁s (hz2 z.2 ⟨hz1.1, hz1.2.1, hz1.2.2, hz3⟩)

/-! ### Isomorphisms of fibres -/

/-- A fibre isomorphism, read on the total space. -/
def Rm (a c : ℕ → F.B) (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val) (k : ℕ)
    (y : F.T) : F.T :=
  open Classical in
  if h : F.F.proj y = a k then (F.realise (c k) ((e k).hom ((F.realise (a k)).symm ⟨y, h⟩))).val
  else y

variable (a c : ℕ → F.B) (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val)

theorem Rm_of {k : ℕ} {y : F.T} (h : F.F.proj y = a k) :
    Rm F a c e k y = (F.realise (c k) ((e k).hom ((F.realise (a k)).symm ⟨y, h⟩))).val :=
  dif_pos h

theorem Rm_realise (k : ℕ) (x : (F.obj (a k)).val.curve.C) :
    Rm F a c e k (F.realise (a k) x).val = (F.realise (c k) ((e k).hom x)).val := by
  rw [Rm_of F a c e (F.realise (a k) x).property, Subtype.coe_eta, Homeomorph.symm_apply_apply]

theorem fam_Rm : Fam F a c (Rm F a c e) := by
  refine ⟨fun k y h => ?_, fun k => ?_, fun k => ?_⟩
  · rw [Rm_of F a c e h]
    exact (F.realise (c k) _).property
  · rw [continuousOn_iff_continuous_restrict]
    have h : (F.F.proj ⁻¹' {a k}).restrict (Rm F a c e k) = fun y =>
        (F.realise (c k) ((e k).toHomeomorph ((F.realise (a k)).symm y))).val := by
      funext y
      exact Rm_of F a c e y.2
    rw [h]
    exact continuous_subtype_val.comp ((F.realise (c k)).continuous.comp
      ((e k).toHomeomorph.continuous.comp (F.realise (a k)).symm.continuous))
  · refine ⟨(e k).lift, (e k).lift.contMDiff, fun z => ?_⟩
    rw [mu, mu, Rm_realise, (e k).hom_ν]

theorem Rm_symm (k : ℕ) (y : F.T) (h : F.F.proj y = a k) :
    Rm F c a (fun k => (e k).symm) k (Rm F a c e k y) = y := by
  set x := (F.realise (a k)).symm ⟨y, h⟩ with hx
  have hy : (F.realise (a k) x).val = y := by rw [hx, Homeomorph.apply_symm_apply]
  rw [← hy, Rm_realise, Rm_realise]
  show (F.realise (a k) ((e k).hom.symm ((e k).hom x))).val = _
  rw [Equiv.symm_apply_apply]

theorem Rm_symm' (k : ℕ) (y : F.T) (h : F.F.proj y = c k) :
    Rm F a c e k (Rm F c a (fun k => (e k).symm) k y) = y := by
  set x := (F.realise (c k)).symm ⟨y, h⟩ with hx
  have hy : (F.realise (c k) x).val = y := by rw [hx, Homeomorph.apply_symm_apply]
  rw [← hy, Rm_realise, Rm_realise]
  show (F.realise (c k) ((e k).hom ((e k).hom.symm x))).val = _
  rw [Equiv.apply_symm_apply]

/-- Convergence at smooth points produces a limiting automorphism of the central fibre. -/
theorem exists_limit_iso (b : F.B) (ha : Tendsto a atTop (𝓝 b)) (hc : Tendsto c atTop (𝓝 b))
    (f f' : F.T → F.T) (hf : Good F b a (Rm F a c e) f)
    (hf' : Good F b c (Rm F c a (fun k => (e k).symm)) f') :
    ∃ γ : MarkedCurve.Iso (F.obj b).val (F.obj b).val, ∀ z,
      Tendsto (fun z : ℕ × F.T => Rm F a c e z.1 z.2) (Lf F a (mu F b z))
        (𝓝 (F.realise b (γ.hom ((F.obj b).val.curve.ν z))).val) := by
  classical
  letI := F.geom.total_hausdorff
  set S := Rm F a c e with hSdef
  set T := Rm F c a (fun k => (e k).symm) with hTdef
  set N := (F.obj b).val.curve.N with hN
  set B : Set N := (F.obj b).val.curve.branchPoints with hBdef
  have hB : B.Finite := finite_branch F b
  have hS : Fam F a c S := fam_Rm F a c e
  have hT : Fam F c a T := fam_Rm F c a (fun k => (e k).symm)
  have hTS : ∀ k y, F.F.proj y = a k → T k (S k y) = y := Rm_symm F a c e
  have hST : ∀ k y, F.F.proj y = c k → S k (T k y) = y := Rm_symm' F a c e
  obtain ⟨Φ, hΦh, hΦ⟩ := exists_lift F b a c ha hc S T hS hT hTS hST f f' hf hf'
  obtain ⟨Ψ, hΨh, hΨ⟩ := exists_lift F b c a hc ha T S hT hS hST hTS f' f hf' hf
  -- the limits are inverse to each other on the curve
  have inv : ∀ (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → ∀ (S T : ℕ → F.T → F.T), Fam F a c S →
      (∀ k y, F.F.proj y = a k → T k (S k y) = y) → ∀ (Φ Ψ : N → N),
      (∀ z, Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a (mu F b z)) (𝓝 (mu F b (Φ z)))) →
      (∀ z, Tendsto (fun z : ℕ × F.T => T z.1 z.2) (Lf F c (mu F b z)) (𝓝 (mu F b (Ψ z)))) →
      ∀ z, mu F b (Ψ (Φ z)) = mu F b z := by
    intro a c ha S T hS hTS Φ Ψ hΦ hΨ z
    have := neBot_Lf F b a ha (proj_mu F b z)
    have hm : Tendsto (fun w : ℕ × F.T => (w.1, S w.1 w.2)) (Lf F a (mu F b z))
        (Lf F c (mu F b (Φ z))) := by
      refine tendsto_Lf F _ _ (tendsto_fst_Lf F a _) (hΦ z) ?_
      filter_upwards [eventually_Lf F a (mu F b z)] with w hw
      exact hS.proj _ _ hw
    have h4 := (hΨ (Φ z)).comp hm
    have h5 : Tendsto (fun w : ℕ × F.T => T w.1 (S w.1 w.2)) (Lf F a (mu F b z))
        (𝓝 (mu F b z)) := by
      refine (tendsto_snd_Lf F a _).congr' ?_
      filter_upwards [eventually_Lf F a (mu F b z)] with w hw
      exact (hTS _ _ hw).symm
    exact tendsto_nhds_unique h4 h5
  have h1 := inv a c ha S T hS hTS Φ Ψ hΦ hΨ
  have h2 := inv c a hc T S hT hST Ψ Φ hΨ hΦ
  have glob : ∀ (Φ Ψ : N → N), Continuous Φ → Continuous Ψ → (∀ z, mu F b (Ψ (Φ z)) = mu F b z) →
      ∀ z, Ψ (Φ z) = z := by
    intro Φ Ψ hΦc hΨc h z
    have h' : (fun z => Ψ (Φ z)) = id := by
      refine Continuous.ext_on (dense_compl_finite hB) (hΨc.comp hΦc) continuous_id fun z hz => ?_
      have hs : mu F b z ∈ Sm F := by
        by_contra hn
        exact hz (mem_branch F b hn)
      exact (mu_smooth_unique F b hs (h z).symm).symm
    exact congrFun h' z
  have hΨΦ := glob Φ Ψ hΦh.continuous hΨh.continuous h1
  have hΦΨ := glob Ψ Φ hΨh.continuous hΦh.continuous h2
  -- well defined on the curve
  have wd : ∀ (a : ℕ → F.B), Tendsto a atTop (𝓝 b) → ∀ (S : ℕ → F.T → F.T) (Φ : N → N),
      (∀ z, Tendsto (fun z : ℕ × F.T => S z.1 z.2) (Lf F a (mu F b z)) (𝓝 (mu F b (Φ z)))) →
      ∀ z w, (F.obj b).val.curve.ν z = (F.obj b).val.curve.ν w →
        (F.obj b).val.curve.ν (Φ z) = (F.obj b).val.curve.ν (Φ w) := by
    intro a ha S Φ hΦ z w h
    have := neBot_Lf F b a ha (proj_mu F b z)
    have hzw : mu F b z = mu F b w := (mu_eq_iff F b z w).2 h
    exact (mu_eq_iff F b _ _).1 (tendsto_nhds_unique (hΦ z) (hzw ▸ hΦ w))
  have wdΦ := wd a ha S Φ hΦ
  have wdΨ := wd c hc T Ψ hΨ
  set ν := (F.obj b).val.curve.ν with hν
  set σ : (F.obj b).val.curve.C → N := Function.surjInv (F.obj b).val.curve.ν_surjective with hσ
  have hσν : ∀ x, ν (σ x) = x := Function.surjInv_eq (F.obj b).val.curve.ν_surjective
  let h : Equiv.Perm (F.obj b).val.curve.C :=
    { toFun := fun x => ν (Φ (σ x))
      invFun := fun x => ν (Ψ (σ x))
      left_inv := fun x => by
        have e1 := wdΨ (σ (ν (Φ (σ x)))) (Φ (σ x)) (hσν _)
        show ν (Ψ (σ (ν (Φ (σ x))))) = x
        rw [e1, hΨΦ, hσν]
      right_inv := fun x => by
        have e1 := wdΦ (σ (ν (Ψ (σ x)))) (Ψ (σ x)) (hσν _)
        show ν (Φ (σ (ν (Ψ (σ x))))) = x
        rw [e1, hΦΨ, hσν] }
  have hhν : ∀ z, h (ν z) = ν (Φ z) := fun z => wdΦ (σ (ν z)) z (hσν _)
  let Φd : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N :=
    { toFun := Φ
      invFun := Ψ
      left_inv := hΨΦ
      right_inv := hΦΨ
      contMDiff_toFun := hΦh
      contMDiff_invFun := hΨh }
  have hmark : ∀ i, h ((F.obj b).val.mark i) = (F.obj b).val.mark i := by
    intro i
    obtain ⟨z, hz⟩ := (F.obj b).val.curve.ν_surjective ((F.obj b).val.mark i)
    have hμz : mu F b z = F.F.mark i b := by
      rw [mu, hz]
      exact F.mark b i
    have := neBot_Lf F b a ha (proj_mu F b z)
    have hmL : Tendsto (fun k => (k, F.F.mark i (a k))) atTop (Lf F a (mu F b z)) := by
      refine tendsto_Lf F (fun k => k) (fun k => F.F.mark i (a k)) tendsto_id ?_
        (Eventually.of_forall fun k => F.F.mark_section i (a k))
      rw [hμz]
      exact (F.F.mark_continuous i).tendsto b |>.comp ha
    have h3 := (hΦ z).comp hmL
    have h4 : Tendsto (fun k => S k (F.F.mark i (a k))) atTop (𝓝 (F.F.mark i b)) := by
      refine ((F.F.mark_continuous i).tendsto b |>.comp hc).congr fun k => ?_
      show F.F.mark i (c k) = Rm F a c e k (F.F.mark i (a k))
      rw [← F.mark (a k) i, Rm_realise, (e k).hom_mark, F.mark]
    have h5 : mu F b (Φ z) = mu F b z := (tendsto_nhds_unique h3 h4).trans hμz.symm
    rw [← hz]
    exact (hhν z).trans ((mu_eq_iff F b _ _).1 h5)
  refine ⟨{ lift := Φd, hom := h, hom_ν := hhν, hom_mark := hmark }, fun z => ?_⟩
  have e1 : (F.realise b (h (ν z))).val = mu F b (Φ z) := by
    rw [hhν]
    rfl
  show Tendsto _ _ (𝓝 (F.realise b (h (ν z))).val)
  rw [e1]
  exact hΦ z

/-- **Properness of the isomorphism functor**, assuming convergence at smooth points. -/
theorem isom_proper_of_limit : (∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
    ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ z₀ : F.T, F.F.proj z₀ = b → z₀ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ y₀ : F.T, F.F.proj y₀ = b ∧ y₀ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ∧
          ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
            Tendsto (fun k => (F.realise (a (φ k)) (x k)).val) atTop (𝓝 z₀) →
            Tendsto (fun k => (F.realise (c (φ k)) ((e (φ k)).hom (x k))).val) atTop (𝓝 y₀)) →
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    ∀ W : MarkedCurve.Iso (F.obj b).val (F.obj b).val → Set (F.T × F.T),
      (∀ γ, IsOpen (W γ)) →
      (∀ γ x, ((F.realise b x).val, (F.realise b (γ.hom x)).val) ∈ W γ) →
      ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧ ∀ a ∈ V, ∀ c ∈ V,
        ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
          ∃ γ : MarkedCurve.Iso (F.obj b).val (F.obj b).val,
            ∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W γ := by
  intro H g n hg F b W hW hgraph
  classical
  by_contra h
  push_neg at h
  letI := F.geom.total_hausdorff
  letI := F.geom.base_hausdorff
  haveI : LocallyCompactSpace F.B := ChartedSpace.locallyCompactSpace (BaseModel g n) F.B
  haveI : FirstCountableTopology F.B := firstCountable_of_charted (BaseModel g n) F.B
  haveI : FirstCountableTopology F.T := firstCountable_of_charted (TotalModel g n) F.T
  obtain ⟨U, hU⟩ := (𝓝 b).exists_antitone_basis
  choose a ha c hc e he using fun k : ℕ => h (interior (U k)) isOpen_interior
    (mem_interior_iff_mem_nhds.2 (hU.toHasBasis.mem_of_mem trivial))
  have hab : Tendsto a atTop (𝓝 b) := hU.tendsto fun k => interior_subset (ha k)
  have hcb : Tendsto c atTop (𝓝 b) := hU.tendsto fun k => interior_subset (hc k)
  obtain ⟨φ₁, hφ₁, h₁⟩ := H g n hg F b a c hab hcb e
  have hab1 : Tendsto (fun k => a (φ₁ k)) atTop (𝓝 b) := hab.comp hφ₁.tendsto_atTop
  have hcb1 : Tendsto (fun k => c (φ₁ k)) atTop (𝓝 b) := hcb.comp hφ₁.tendsto_atTop
  obtain ⟨φ₂, hφ₂, h₂⟩ := H g n hg F b (fun k => c (φ₁ k)) (fun k => a (φ₁ k)) hcb1 hab1
    (fun k => (e (φ₁ k)).symm)
  set a' : ℕ → F.B := fun k => a (φ₁ (φ₂ k)) with ha'
  set c' : ℕ → F.B := fun k => c (φ₁ (φ₂ k)) with hc'
  set e' : ∀ k, MarkedCurve.Iso (F.obj (a' k)).val (F.obj (c' k)).val := fun k => e (φ₁ (φ₂ k))
    with he'
  have hab' : Tendsto a' atTop (𝓝 b) := hab1.comp hφ₂.tendsto_atTop
  have hcb' : Tendsto c' atTop (𝓝 b) := hcb1.comp hφ₂.tendsto_atTop
  have hf : ∀ p, F.F.proj p = b → p ∈ Sm F → ∃ q, F.F.proj q = b ∧ q ∈ Sm F ∧
      Tendsto (fun z : ℕ × F.T => Rm F a' c' e' z.1 z.2) (Lf F a' p) (𝓝 q) := by
    intro p hp hs
    obtain ⟨q, hq, hqs, hx⟩ := h₁ p hp hs
    refine ⟨q, hq, hqs, ?_⟩
    have h3 : Tendsto (fun z : ℕ × F.T =>
        Rm F (fun k => a (φ₁ k)) (fun k => c (φ₁ k)) (fun k => e (φ₁ k)) z.1 z.2)
        (Lf F (fun k => a (φ₁ k)) p) (𝓝 q) := by
      refine tendsto_of_full F b (fun k => a (φ₁ k)) hab1
        (Rm F (fun k => a (φ₁ k)) (fun k => c (φ₁ k)) (fun k => e (φ₁ k))) hp
        fun y hy hyp => ?_
      have h4 := hx (fun k => (F.realise (a (φ₁ k))).symm ⟨y k, hy k⟩)
        (hyp.congr fun k => by rw [Homeomorph.apply_symm_apply])
      refine h4.congr fun k => ?_
      exact (Rm_of F (fun k => a (φ₁ k)) (fun k => c (φ₁ k)) (fun k => e (φ₁ k)) (hy k)).symm
    have hm : Tendsto (fun z : ℕ × F.T => (φ₂ z.1, z.2)) (Lf F a' p)
        (Lf F (fun k => a (φ₁ k)) p) :=
      tendsto_Lf F _ _ (hφ₂.tendsto_atTop.comp (tendsto_fst_Lf F a' p)) (tendsto_snd_Lf F a' p)
        (eventually_Lf F a' p)
    exact h3.comp hm
  have hf' : ∀ p, F.F.proj p = b → p ∈ Sm F → ∃ q, F.F.proj q = b ∧ q ∈ Sm F ∧
      Tendsto (fun z : ℕ × F.T => Rm F c' a' (fun k => (e' k).symm) z.1 z.2) (Lf F c' p)
        (𝓝 q) := by
    intro p hp hs
    obtain ⟨q, hq, hqs, hx⟩ := h₂ p hp hs
    refine ⟨q, hq, hqs, tendsto_of_full F b c' hcb' (Rm F c' a' (fun k => (e' k).symm)) hp
      fun y hy hyp => ?_⟩
    have h4 := hx (fun k => (F.realise (c' k)).symm ⟨y k, hy k⟩)
      (hyp.congr fun k => by rw [Homeomorph.apply_symm_apply])
    refine h4.congr fun k => ?_
    exact (Rm_of F c' a' (fun k => (e' k).symm) (hy k)).symm
  have mk : ∀ (P : F.T → F.T → Prop), (∀ p, F.F.proj p = b → p ∈ Sm F → ∃ q, P p q) →
      ∃ f : F.T → F.T, ∀ p, F.F.proj p = b → p ∈ Sm F → P p (f p) := by
    intro P hP
    have hx : ∀ p, ∃ q, F.F.proj p = b → p ∈ Sm F → P p q := by
      intro p
      by_cases hp : F.F.proj p = b ∧ p ∈ Sm F
      · obtain ⟨q, hq⟩ := hP p hp.1 hp.2
        exact ⟨q, fun _ _ => hq⟩
      · exact ⟨p, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
    choose f hf using hx
    exact ⟨f, hf⟩
  obtain ⟨f, hfG⟩ := mk _ hf
  obtain ⟨f', hf'G⟩ := mk _ hf'
  obtain ⟨γ, hγ⟩ := exists_limit_iso F a' c' e' b hab' hcb' f f' hfG hf'G
  choose x hx using fun k => he (φ₁ (φ₂ k)) γ
  obtain ⟨K, hK, hKb⟩ := exists_compact_mem_nhds b
  have hpr : ∀ (d : F.B) z, F.F.proj (F.realise d z).val = d := fun d z => (F.realise d z).property
  set y : ℕ → F.T × F.T := fun k =>
    ((F.realise (a' k) (x k)).val, (F.realise (c' k) ((e' k).hom (x k))).val) with hy
  have hC : IsCompact ((F.F.proj ⁻¹' K) ×ˢ (F.F.proj ⁻¹' K)) :=
    (F.proper K hK).prod (F.proper K hK)
  have hmem : ∀ᶠ k in atTop, y k ∈ (F.F.proj ⁻¹' K) ×ˢ (F.F.proj ⁻¹' K) := by
    filter_upwards [hab'.eventually hKb, hcb'.eventually hKb] with k h1 h2
    refine ⟨?_, ?_⟩
    · show F.F.proj (F.realise (a' k) (x k)).val ∈ K
      rw [hpr]
      exact h1
    · show F.F.proj (F.realise (c' k) ((e' k).hom (x k))).val ∈ K
      rw [hpr]
      exact h2
  obtain ⟨p, -, ψ, hψ, hlim⟩ := hC.tendsto_subseq' hmem.frequently
  have hlim1 : Tendsto (fun k => (F.realise (a' (ψ k)) (x (ψ k))).val) atTop (𝓝 p.1) :=
    hlim.fst_nhds
  have hlim2 : Tendsto (fun k => (F.realise (c' (ψ k)) ((e' (ψ k)).hom (x (ψ k)))).val) atTop
      (𝓝 p.2) := hlim.snd_nhds
  have hout : p ∈ (W γ)ᶜ :=
    (hW γ).isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun k => hx (ψ k))
  have hp1 : F.F.proj p.1 = b := by
    have h1 : Tendsto (fun k => a' (ψ k)) atTop (𝓝 (F.F.proj p.1)) :=
      ((F.F.proj_continuous.tendsto p.1).comp hlim1).congr fun k => hpr _ _
    exact tendsto_nhds_unique h1 (hab'.comp hψ.tendsto_atTop)
  obtain ⟨z, hz⟩ := mu_surj F b hp1
  have hm : Tendsto (fun k => (ψ k, (F.realise (a' (ψ k)) (x (ψ k))).val)) atTop
      (Lf F a' (mu F b z)) := by
    refine tendsto_Lf F ψ (fun k => (F.realise (a' (ψ k)) (x (ψ k))).val) hψ.tendsto_atTop ?_
      (Eventually.of_forall fun k => hpr _ _)
    rw [hz]
    exact hlim1
  have h3 := (hγ z).comp hm
  have h4 : p.2 = (F.realise b (γ.hom ((F.obj b).val.curve.ν z))).val := by
    refine tendsto_nhds_unique hlim2 (h3.congr fun k => ?_)
    show Rm F a' c' e' (ψ k) (F.realise (a' (ψ k)) (x (ψ k))).val = _
    rw [Rm_realise]
  apply hout
  have hp : p = ((F.realise b ((F.obj b).val.curve.ν z)).val,
      (F.realise b (γ.hom ((F.obj b).val.curve.ν z))).val) := Prod.ext hz.symm h4
  rw [hp]
  exact hgraph γ _

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

end

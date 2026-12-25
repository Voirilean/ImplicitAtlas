import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Glue.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic

/-!
# Gluing a solution of the nodal Cousin problem to a local classification

Kodaira–Spencer completeness, the gluing step, at a nodal fibre; Deligne–Mumford 1969 §1,
Lemma (1.4).

In the matched node coordinates the map of total spaces preserves `(X, Y)`, so it is injective on
the fibres of a node domain and maps it onto the corresponding node domain of the target fibre.
Away from the nodes it is given by the fibre maps `u_i`.  Properness gives injectivity on nearby
fibres; the image of a nearby fibre is open and closed in the connected target fibre.  The lift to
the normalizations is first defined where the image is smooth and then extended over the finitely
many remaining points.  Nearby fibres may still be nodal.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

/-- A punctured neighbourhood avoids a finite set. -/
theorem eventually_punctured_not_mem {M : Type*} [TopologicalSpace M] [T1Space M] {S : Set M}
    (hS : S.Finite) (z : M) : ∀ᶠ w in 𝓝[≠] z, w ∉ S := by
  have h1 : ((S \ {z})ᶜ : Set M) ∈ 𝓝 z :=
    (hS.subset diff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hne hwS
  exact hw ⟨hwS, hne⟩

/-- The normalization map of a nodal curve pulls finite sets back to finite sets. -/
theorem finite_preimage_ν (Γ : NodalCurve) {S : Set Γ.C} (hS : S.Finite) : (Γ.ν ⁻¹' S).Finite := by
  refine hS.preimage' fun c _ => ?_
  by_cases h : ∃ a, Γ.ν a = c
  · obtain ⟨a, ha⟩ := h
    by_cases h' : ∃ a', a' ≠ a ∧ Γ.ν a' = c
    · obtain ⟨a', hne, ha'⟩ := h'
      refine (Set.toFinite {a, a'}).subset fun x hx => ?_
      have hx' : Γ.ν x = c := hx
      rcases Γ.fibre_le_two a a' x (ha.trans ha'.symm) (ha.trans hx'.symm) with h | h | h
      · exact absurd h.symm hne
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · refine (Set.finite_singleton a).subset fun x hx => ?_
      by_contra hxa
      exact h' ⟨x, hxa, hx⟩
  · exact Set.finite_empty.subset fun x hx => h ⟨x, hx⟩

section Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]

/-- A holomorphic map of Riemann surfaces which is injective near a point is open there. -/
theorem nhds_le_map_of_injOn (h : M → N) (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (x : M)
    {S : Set M} (hS : S ∈ 𝓝 x) (hinj : InjOn h S) : 𝓝 (h x) ≤ Filter.map h (𝓝 x) := by
  let e₀ := chartAt ℂ x
  let e₁ := chartAt ℂ (h x)
  let k : ℂ → ℂ := fun w => e₁ (h (e₀.symm w))
  have hk : AnalyticAt ℂ k (e₀ x) := analyticAt_inCharts h hh x
  have hx₀ : x ∈ e₀.source := mem_chart_source _ x
  have hev : ∀ᶠ y in 𝓝 x, y ∈ S ∧ y ∈ e₀.source ∧ h y ∈ e₁.source :=
    Filter.Eventually.and hS (Filter.Eventually.and (e₀.open_source.mem_nhds hx₀)
      (hh.continuous.continuousAt.preimage_mem_nhds
        (e₁.open_source.mem_nhds (mem_chart_source _ _))))
  have hkx : k (e₀ x) = e₁ (h x) := by simp only [k, e₀.left_inv hx₀]
  rcases hk.eventually_constant_or_nhds_le_map_nhds with hc | ho
  · exfalso
    have hiso : ∀ᶠ y in 𝓝 x, y = x := by
      filter_upwards [hev, (e₀.continuousAt hx₀).eventually hc] with y hy hcy
      have h1 : k (e₀ y) = k (e₀ x) := hcy
      simp only [k, e₀.left_inv hy.2.1, e₀.left_inv hx₀] at h1
      exact hinj hy.1 (mem_of_mem_nhds hS) (e₁.injOn hy.2.2 (mem_chart_source _ _) h1)
    have ht : Tendsto e₀.symm (𝓝 (e₀ x)) (𝓝 x) := by
      have := e₀.continuousAt_symm (mem_chart_target ℂ x)
      rwa [ContinuousAt, e₀.left_inv hx₀] at this
    have hw : ∀ᶠ w in 𝓝 (e₀ x), w = e₀ x := by
      filter_upwards [ht.eventually hiso, e₀.open_target.mem_nhds (mem_chart_target ℂ x)]
        with w hw ht'
      rw [← e₀.right_inv ht', hw]
    have h3 : ∀ᶠ w in 𝓝[≠] (e₀ x), False := by
      filter_upwards [hw.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w h hne
      exact hne h
    exact h3.exists.elim fun _ h => h
  · have h1 : Filter.map h (𝓝 x) = Filter.map e₁.symm (Filter.map k (Filter.map e₀ (𝓝 x))) := by
      rw [Filter.map_map, Filter.map_map]
      refine Filter.map_congr ?_
      filter_upwards [hev] with y hy
      simp only [Function.comp_apply, k, e₀.left_inv hy.2.1, e₁.left_inv hy.2.2]
    rw [h1, e₀.map_nhds_eq hx₀]
    refine le_trans ?_ (Filter.map_mono ho)
    rw [hkx, e₁.symm.map_nhds_eq (e₁.map_source (mem_chart_source _ _)),
      e₁.left_inv (mem_chart_source _ _)]

/-- A lift through a continuous map with finite fibres, holomorphic off a finite set, extends
holomorphically over that set. -/
theorem exists_lift_extension [T2Space M] [T2Space N] [CompactSpace N] {X : Type*}
    [TopologicalSpace X] [T2Space X] {B : Set M} (hB : B.Finite) (f : M → N) (ρ : N → X)
    (h : M → X) (hρ : Continuous ρ) (hh : Continuous h) (hfin : ∀ x, (ρ ⁻¹' {x}).Finite)
    (hf : ∀ z ∉ B, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f z) (hρf : ∀ z ∉ B, ρ (f z) = h z) :
    ∃ Φ : M → N, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ ∧ ∀ z, ρ (Φ z) = h z := by
  classical
  have hpunct : ∀ z₁ : M, ∀ᶠ z in 𝓝[≠] z₁, z ∉ B := eventually_punctured_not_mem hB
  have hlim : ∀ z₁, ∃ y, z₁ ∈ B → Tendsto f (𝓝[≠] z₁) (𝓝 y) ∧ ρ y = h z₁ := by
    intro z₁
    by_cases hz₁ : z₁ ∈ B
    swap
    · exact ⟨f z₁, fun h => absurd h hz₁⟩
    have := neBot_punctured z₁
    set P : Set N := ρ ⁻¹' {h z₁} with hP
    obtain ⟨U, hU, hUd⟩ := (hfin (h z₁)).t2_separation
    have hcl : ∀ y, MapClusterPt y (𝓝[≠] z₁) f → y ∈ P := by
      intro y hy
      obtain ⟨u, hu, huy⟩ := (mapClusterPt_iff_ultrafilter).1 hy
      have h1 : Tendsto (fun z => ρ (f z)) u (𝓝 (ρ y)) := (hρ.tendsto y).comp huy
      have h2 : Tendsto (fun z => ρ (f z)) u (𝓝 (h z₁)) := by
        refine ((hh.tendsto z₁).mono_left (le_trans hu nhdsWithin_le_nhds)).congr' ?_
        filter_upwards [hu (hpunct z₁)] with z hz
        exact (hρf z hz).symm
      exact tendsto_nhds_unique h1 h2
    have hVo : IsOpen (⋃ y ∈ P, U y) := isOpen_biUnion fun y _ => (hU y).2
    have hevV : ∀ᶠ z in 𝓝[≠] z₁, f z ∈ ⋃ y ∈ P, U y := by
      by_contra h
      have h' : ∃ᶠ z in 𝓝[≠] z₁, f z ∈ (⋃ y ∈ P, U y)ᶜ := not_eventually.1 h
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
    have hgood : ∀ᶠ w in 𝓝[≠] (χ z₁), w ∈ χ.target ∧ χ.symm w ∉ B ∧
        f (χ.symm w) ∈ ⋃ y ∈ P, U y :=
      (eventually_nhdsWithin_of_eventually_nhds
        (χ.open_target.eventually_mem (mem_chart_target ℂ z₁))).and
        ((hsymm.eventually (hpunct z₁)).and (hsymm.eventually hevV))
    obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hgood)
    set A : Set ℂ := {x : ℂ | 0 < ‖x - χ z₁‖ ∧ ‖x - χ z₁‖ < r} with hA
    have hAg : ∀ w ∈ A, w ∈ χ.target ∧ χ.symm w ∉ B ∧ f (χ.symm w) ∈ ⋃ y ∈ P, U y := by
      intro w hw
      refine hrP (by rw [dist_eq_norm]; exact hw.2) ?_
      intro e
      have h1 := hw.1
      rw [show w = χ z₁ from e, sub_self, norm_zero] at h1
      exact lt_irrefl _ h1
    have hAc : IsPreconnected ((fun w => f (χ.symm w)) '' A) := by
      refine (isPreconnected_annulus _ 0 r le_rfl).image _ fun w hw => ?_
      have h1 := hAg w hw
      exact ((hf _ h1.2.1).continuousAt.comp (χ.continuousAt_symm h1.1)).continuousWithinAt
    set w₀ : ℂ := χ z₁ + (r / 2 : ℝ) with hw₀
    have hw₀A : w₀ ∈ A := by
      have e : ‖w₀ - χ z₁‖ = r / 2 := by
        rw [hw₀, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [e]; linarith, by rw [e]; linarith⟩
    obtain ⟨y₁, hy₁P, hy₁⟩ := mem_iUnion₂.1 (hAg w₀ hw₀A).2.2
    have hsub : (fun w => f (χ.symm w)) '' A ⊆ U y₁ := by
      refine hAc.subset_left_of_subset_union (hU y₁).2
        (isOpen_biUnion (s := P \ {y₁}) (f := U) fun y _ => (hU y).2) ?_ ?_
        ⟨_, mem_image_of_mem _ hw₀A, hy₁⟩
      · refine disjoint_iUnion₂_right.2 fun y hy => ?_
        exact hUd hy₁P hy.1 (fun e => hy.2 (mem_singleton_iff.2 e.symm))
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨y, hyP, hy⟩ := mem_iUnion₂.1 (hAg w hw).2.2
        by_cases hyy : y = y₁
        · exact Or.inl (hyy ▸ hy)
        · exact Or.inr (mem_biUnion (show y ∈ P \ {y₁} from ⟨hyP, hyy⟩) hy)
    have hev1 : ∀ᶠ z in 𝓝[≠] z₁, f z ∈ U y₁ := by
      have h1 : χ.source ∩ χ ⁻¹' ball (χ z₁) r ∈ 𝓝 z₁ :=
        inter_mem (χ.open_source.mem_nhds (mem_chart_source ℂ z₁))
          ((χ.continuousAt (mem_chart_source ℂ z₁)).preimage_mem_nhds (ball_mem_nhds _ hr))
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hne
      have hzA : χ z ∈ A := by
        refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun e => hne ?_), ?_⟩
        · exact χ.injOn hz.1 (mem_chart_source ℂ z₁) e
        · rw [← dist_eq_norm]
          exact hz.2
      have := hsub (mem_image_of_mem _ hzA)
      rwa [χ.left_inv hz.1] at this
    refine ⟨y₁, fun _ => ⟨isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ => mem_univ _) fun y _ hy => ?_, hy₁P⟩⟩
    by_contra hne
    have hyP := hcl y hy
    have hmem : y ∈ closure (U y₁) := by
      obtain ⟨u, hu, huy⟩ := (mapClusterPt_iff_ultrafilter).1 hy
      exact mem_closure_of_tendsto huy (hu hev1)
    have hdis : Disjoint (U y) (closure (U y₁)) :=
      (hUd hyP hy₁P hne).closure_right (hU y).2
    exact Set.disjoint_left.1 hdis (hU y).1 hmem
  choose y hy using hlim
  set Φ : M → N := fun z => if z ∈ B then y z else f z with hΦ
  have hΦρ : ∀ z, ρ (Φ z) = h z := by
    intro z
    by_cases hz : z ∈ B
    · rw [show Φ z = y z from if_pos hz]
      exact (hy z hz).2
    · rw [show Φ z = f z from if_neg hz]
      exact hρf z hz
  refine ⟨Φ, fun z₁ => ?_, hΦρ⟩
  have hBo : IsOpen (Bᶜ : Set M) := hB.isClosed.isOpen_compl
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
    exact (hy z₁ hz₁).1.congr' hΦf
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

end Surfaces

set_option maxHeartbeats 1600000 in
/-- Glue a solution of the nodal Cousin problem to a local classification. -/
theorem classification_of_nodal_cousin_solution :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (δ : ℕ) (q : Fin δ → (F.obj b).val.curve.C),
      (hq_inj : Function.Injective q) →
      (hq_nodes : ∀ j, q j ∈ (F.obj b).val.curve.nodes) →
      (hq_all : ∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x) →
      (hδle : δ ≤ 3 * g + n - 3) →
      
    ∀ (Vn : Set F.B) (δr : ℝ) (O : Fin δ → Set F.T) (X Y : Fin δ → F.T → ℂ)
      (τ : Fin δ → F.B → ℂ) (Z : Fin δ → F.B → ℂ → ℂ → F.T),
      (hVn : IsOpen Vn) →
      (hbVn : b ∈ Vn) →
      (hδr : 0 < δr) →
      (hO : ∀ j, IsOpen (O j)) →
      (hpO : ∀ j, (F.realise b (q j)).val ∈ O j) →
      (hX : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X j) (O j)) →
      (hY : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y j) (O j)) →
      (hτ : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) Vn) →
      (hX0 : ∀ j, X j (F.realise b (q j)).val = 0) →
      (hY0 : ∀ j, Y j (F.realise b (q j)).val = 0) →
      (hτb : ∀ j, τ j b = 0) →
      (hproj : ∀ j, ∀ z ∈ O j, F.F.proj z ∈ Vn) →
      (hbound : ∀ j, ∀ z ∈ O j, ‖X j z‖ < δr ∧ ‖Y j z‖ < δr) →
      (hprod : ∀ j, ∀ z ∈ O j, X j z * Y j z = τ j (F.F.proj z)) →
      (hinj : ∀ j, ∀ z ∈ O j, ∀ z' ∈ O j, F.F.proj z = F.F.proj z' →
        X j z = X j z' → Y j z = Y j z' → z = z') →
      (hns : ∀ j, ∀ z ∈ O j, (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X j z = 0 ∧ Y j z = 0)) →
      (hsurj : ∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ j a →
        ∃ z ∈ O j, F.F.proj z = a ∧ X j z = x ∧ Y j z = y) →
      (hZ : ∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ j a →
        Z j a x y ∈ O j ∧ F.F.proj (Z j a x y) = a ∧
          X j (Z j a x y) = x ∧ Y j (Z j a x y) = y) →
      (hZhol : ∀ j, ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
          𝓘(ℂ, TotalModel g n) ω
          (fun p : (F.B × ℂ) × ℂ => Z j p.1.1 p.1.2 p.2)
          {p | p.1.1 ∈ Vn ∧ ‖p.1.2‖ < δr ∧ ‖p.2‖ < δr ∧ p.1.2 * p.2 = τ j p.1.1}) →
      (hjm : ∀ j j', j ≠ j' → ∀ a ∈ Vn, ∀ z ∈ O j, F.F.proj z = a →
        ∀ z' ∈ O j', F.F.proj z' = a → z ≠ z') →
      
    ∀ (Vn' : Set Q.B) (O' : Fin δ → Set Q.T) (X' Y' : Fin δ → Q.T → ℂ)
      (τ' : Fin δ → Q.B → ℂ),
      (hVn' : IsOpen Vn') →
      (hcVn' : c ∈ Vn') →
      (hO' : ∀ j, IsOpen (O' j)) →
      (hpO' : ∀ j, (Q.realise c (e.hom (q j))).val ∈ O' j) →
      (hX' : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X' j) (O' j)) →
      (hY' : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y' j) (O' j)) →
      (hτ' : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') →
      (hX0' : ∀ j, X' j (Q.realise c (e.hom (q j))).val = 0) →
      (hY0' : ∀ j, Y' j (Q.realise c (e.hom (q j))).val = 0) →
      (hτc : ∀ j, τ' j c = 0) →
      (hproj' : ∀ j, ∀ z ∈ O' j, Q.F.proj z ∈ Vn') →
      (hbound' : ∀ j, ∀ z ∈ O' j, ‖X' j z‖ < δr ∧ ‖Y' j z‖ < δr) →
      (hprod' : ∀ j, ∀ z ∈ O' j, X' j z * Y' j z = τ' j (Q.F.proj z)) →
      (hinj' : ∀ j, ∀ z ∈ O' j, ∀ z' ∈ O' j, Q.F.proj z = Q.F.proj z' →
        X' j z = X' j z' → Y' j z = Y' j z' → z = z') →
      (hns' : ∀ j, ∀ z ∈ O' j, (z ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X' j z = 0 ∧ Y' j z = 0)) →
      (hsurj' : ∀ j, ∀ a ∈ Vn', ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ' j a →
        ∃ z ∈ O' j, Q.F.proj z = a ∧ X' j z = x ∧ Y' j z = y) →
      (hmatch : ∀ j, ∀ x : (F.obj b).val.curve.C,
        ((F.realise b x).val ∈ O j ↔ (Q.realise c (e.hom x)).val ∈ O' j)) →
      (hmatchX : ∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ O j →
        X j (F.realise b x).val = X' j (Q.realise c (e.hom x)).val ∧
        Y j (F.realise b x).val = Y' j (Q.realise c (e.hom x)).val) →
      (hjm' : ∀ j j', j ≠ j' → ∀ a ∈ Vn', ∀ z ∈ O' j, Q.F.proj z = a →
        ∀ z' ∈ O' j', Q.F.proj z' = a → z ≠ z') →
      
    ∀ (m : ℕ) (V : Set F.B) (V' : Set Q.B) (W : Fin m → Set F.T) (W' : Fin m → Set Q.T)
      (φ : Fin m → F.T → ℂ) (φ' : Fin m → Q.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T) (ψ' : Fin m → ℂ → Q.B → Q.T),
      (hV : IsOpen V) →
      (hbV : b ∈ V) →
      (hW : ∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
          ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
        (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) →
      (hV' : IsOpen V') →
      (hcV' : c ∈ V') →
      (hW' : ∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
          ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
        (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) →
      (hcover : ∀ x : (F.obj b).val.curve.C,
        (∃ j, (F.realise b x).val ∈ O j) ∨
          ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = (F.realise b x).val) →
      (hcover' : ∀ x : (Q.obj c).val.curve.C,
        (∃ j, (Q.realise c x).val ∈ O' j) ∨
          ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ' i z c = (Q.realise c x).val) →
      (hmatchψ : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
        (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) →
      (hmarks : ∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
        ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) →
      
      ∀ (U : Set Q.B) (f : Q.B → F.B) (u : Fin m → ℂ → Q.B → ℂ),
      (hUo : IsOpen U) →
      (hcU : c ∈ U) →
      (hUV' : U ⊆ V') →
      (hUVn' : U ⊆ Vn') →
      (hfc : f c = b) →
      (hfV : Set.MapsTo f U (V ∩ Vn)) →
      (hf : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f U) →
      (hτeq : ∀ j, ∀ t ∈ U, τ j (f t) = τ' j t) →
      (hu : ∀ i, ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × Q.B => u i p.1 p.2) (Metric.ball (0 : ℂ) (3/4) ×ˢ U)) →
      (hu1 : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ t ∈ U, u i z t ∈ Metric.ball (0 : ℂ) 1) →
      (huc : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), u i z c = z) →
      (hu0 : ∀ (k : Fin n) (i : Fin m), (∀ t ∈ V, ψ i 0 t = F.F.mark k t) →
        (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) → ∀ t ∈ U, u i 0 t = 0) →
      (hcompat : ∀ i j, ∀ z ∈ Metric.ball (0 : ℂ) (3/4), ∀ z' ∈ Metric.ball (0 : ℂ) (3/4),
        ∀ t ∈ U, ψ' i z t = ψ' j z' t → ψ i (u i z t) (f t) = ψ j (u j z' t) (f t)) →
      (hnodecompat : ∀ j i, ∀ z ∈ W' i, φ' i z ∈ Metric.ball (0 : ℂ) (3/4) →
        Q.F.proj z ∈ U → z ∈ O' j →
        ψ i (u i (φ' i z) (Q.F.proj z)) (f (Q.F.proj z)) =
          Z j (f (Q.F.proj z)) (X' j z) (Y' j z)) →
      
      Nonempty (LocalClassification F Q b c e) := by
  intro g n _ F b _ Q c e δ q _ _ _ _ Vn δr O X Y τ Z _ hbVn _ hO _ _ _ _ _ _ hτb hproj hbound hprod
    hinj _ _ hZ hZhol _ Vn' O' X' Y' τ' _ _ hO' _ hX' hY' _ _ _ _ hproj' hbound' hprod' hinj' _
    hsurj' hmatch hmatchX hjm' m V V' W W' φ φ' ψ ψ' _ _ h _ hcV' h' hcover hcover' hmatchψ hmarks
    U f u hUo hcU hUV' hUVn' hfc hfV hf hτeq hu hu1 huc hu0 hcompat hnodecompat
  classical
  haveI := Q.geom.base_hausdorff
  haveI := Q.geom.total_hausdorff
  haveI := F.geom.total_hausdorff
  haveI := (F.obj b).val.curve.connected
  obtain ⟨x0⟩ : Nonempty (F.obj b).val.curve.C := inferInstance
  let y0 : F.T := (F.realise b x0).val
  have h34 : Metric.ball (0 : ℂ) (1/2) ⊆ Metric.ball (0 : ℂ) (3/4) :=
    Metric.ball_subset_ball (by norm_num)
  have h1b : Metric.ball (0 : ℂ) (1/2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  have h341 : Metric.ball (0 : ℂ) (3/4) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  let cov : Q.T → Fin m → Prop := fun y i => y ∈ W' i ∧ φ' i y ∈ Metric.ball (0 : ℂ) (3/4)
  let uN : Q.T → Fin δ → F.T := fun y j => Z j (f (Q.F.proj y)) (X' j y) (Y' j y)
  let uT : Q.T → F.T := fun y =>
    if hy : ∃ i, cov y i then
      ψ hy.choose (u hy.choose (φ' hy.choose y) (Q.F.proj y)) (f (Q.F.proj y))
    else if hy' : ∃ j, y ∈ O' j then uN y hy'.choose else y0
  have hψ' : ∀ i, ∀ y ∈ W' i, ψ' i (φ' i y) (Q.F.proj y) = y := fun i y hy =>
    ((h' i).2.2.2.2.2 y hy).2
  have hZu : ∀ j y, y ∈ O' j → Q.F.proj y ∈ U → uN y j ∈ O j ∧
      F.F.proj (uN y j) = f (Q.F.proj y) ∧ X j (uN y j) = X' j y ∧ Y j (uN y j) = Y' j y := by
    intro j y hy hU
    exact hZ j _ (hfV hU).2 _ _ (hbound' j y hy).1 (hbound' j y hy).2
      ((hprod' j y hy).trans (hτeq j _ hU).symm)
  have huT : ∀ i y, cov y i → Q.F.proj y ∈ U →
      uT y = ψ i (u i (φ' i y) (Q.F.proj y)) (f (Q.F.proj y)) := by
    intro i y hc hU
    have hex : ∃ j, cov y j := ⟨i, hc⟩
    have hj := hex.choose_spec
    simp only [uT, dif_pos hex]
    exact hcompat _ i _ hj.2 _ hc.2 _ hU ((hψ' _ y hj.1).trans (hψ' i y hc.1).symm)
  have hdisj : ∀ j j' y, y ∈ O' j → y ∈ O' j' → j = j' := by
    intro j j' y h1 h2
    by_contra hne
    exact hjm' j j' hne _ (hproj' j y h1) y h1 rfl y h2 rfl rfl
  have huN : ∀ j y, y ∈ O' j → Q.F.proj y ∈ U → uT y = uN y j := by
    intro j y hy hU
    by_cases hex : ∃ i, cov y i
    · have hi := hex.choose_spec
      simp only [uT, dif_pos hex]
      exact hnodecompat j _ y hi.1 hi.2 hU hy
    · have hex' : ∃ j, y ∈ O' j := ⟨j, hy⟩
      simp only [uT, dif_neg hex, dif_pos hex']
      rw [hdisj _ j y hex'.choose_spec hy]
  have hccov : ∀ y, Q.F.proj y = c → (∃ j, y ∈ O' j) ∨
      ∃ i, y ∈ W' i ∧ φ' i y ∈ Metric.ball (0 : ℂ) (1/2) := by
    intro y hy
    obtain ⟨x', hx'⟩ : ∃ x', (Q.realise c x').val = y :=
      ⟨(Q.realise c).symm ⟨y, hy⟩, by rw [Homeomorph.apply_symm_apply]⟩
    rcases hcover' x' with ⟨j, hj⟩ | ⟨i, z, hz, hψz⟩
    · exact Or.inl ⟨j, hx' ▸ hj⟩
    · have h2 := (h' i).2.2.2.2.1 z (h1b hz) c hcV'
      refine Or.inr ⟨i, ?_, ?_⟩
      · rw [← hx', ← hψz]
        exact h2.1
      · rw [← hx', ← hψz, h2.2.2]
        exact hz
  have hcentral : ∀ x : (F.obj b).val.curve.C,
      uT (Q.realise c (e.hom x)).val = (F.realise b x).val := by
    intro x
    have hp : Q.F.proj (Q.realise c (e.hom x)).val = c := (Q.realise c (e.hom x)).2
    have hpb : F.F.proj (F.realise b x).val = b := (F.realise b x).2
    rcases hcover x with ⟨j, hj⟩ | ⟨i, z, hz, hψz⟩
    · have hy := (hmatch j x).1 hj
      obtain ⟨hX1, hY1⟩ := hmatchX j x hj
      have hb1 := hbound j _ hj
      have hxy : X j (F.realise b x).val * Y j (F.realise b x).val = τ j b := by
        rw [hprod j _ hj, hpb]
      have hZ1 := hZ j b hbVn _ _ hb1.1 hb1.2 hxy
      rw [huN j _ hy (by rw [hp]; exact hcU)]
      show Z j (f (Q.F.proj (Q.realise c (e.hom x)).val)) (X' j (Q.realise c (e.hom x)).val)
        (Y' j (Q.realise c (e.hom x)).val) = (F.realise b x).val
      rw [hp, hfc, ← hX1, ← hY1]
      exact hinj j _ hZ1.1 _ hj (hZ1.2.1.trans hpb.symm) hZ1.2.2.1 hZ1.2.2.2
    · have h1 := hmatchψ i z (h1b hz) x hψz.symm
      have h2 := (h' i).2.2.2.2.1 z (h1b hz) c hcV'
      have hφ : φ' i (Q.realise c (e.hom x)).val = z := by rw [h1, h2.2.2]
      have hc : cov (Q.realise c (e.hom x)).val i :=
        ⟨h1 ▸ h2.1, by rw [hφ]; exact h34 hz⟩
      rw [huT i _ hc (by rw [hp]; exact hcU), hφ, hp, huc i z (h34 hz), hfc, hψz]
  -- neighbourhood on which every point is covered
  let Om : Set Q.T := (⋃ i, W' i ∩ φ' i ⁻¹' Metric.ball (0 : ℂ) (3/4)) ∪ ⋃ j, O' j
  have hOm : IsOpen Om := (isOpen_iUnion fun i =>
    (h' i).2.2.1.continuousOn.isOpen_inter_preimage (h' i).1 Metric.isOpen_ball).union
      (isOpen_iUnion hO')
  obtain ⟨N3, hN3o, hcN3, hN3⟩ := fibre_tube Q c Om hOm (fun y hy => by
    rcases hccov y hy with ⟨j, hj⟩ | ⟨i, hi1, hi2⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)
    · exact Or.inl (mem_iUnion.2 ⟨i, hi1, h34 hi2⟩))
  let U0 : Set Q.B := U ∩ N3
  have hU0o : IsOpen U0 := hUo.inter hN3o
  have hcU0 : c ∈ U0 := ⟨hcU, hcN3⟩
  have hcovU0 : ∀ y, Q.F.proj y ∈ U0 → (∃ i, cov y i) ∨ ∃ j, y ∈ O' j := by
    intro y hy
    rcases hN3 hy.2 with h1 | h1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact Or.inl ⟨i, hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      exact Or.inr ⟨j, hj⟩
  have hsmooth : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω uT
      (Q.F.proj ⁻¹' U0) := by
    intro y hy
    rcases hcovU0 y hy with ⟨i, hc⟩ | ⟨j, hj⟩
    · let Ω : Set Q.T := (W' i ∩ φ' i ⁻¹' Metric.ball (0 : ℂ) (3/4)) ∩ Q.F.proj ⁻¹' U
      have hΩ : IsOpen Ω :=
        ((h' i).2.2.1.continuousOn.isOpen_inter_preimage (h' i).1 Metric.isOpen_ball).inter
          (hUo.preimage Q.F.proj_continuous)
      have hyΩ : y ∈ Ω := ⟨hc, hy.1⟩
      have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) Ω :=
        (h' i).2.2.1.mono fun y hy => hy.1.1
      have h2 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω Q.F.proj Ω :=
        Q.hol.contMDiffOn
      have h4 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
          (fun y => u i (φ' i y) (Q.F.proj y)) Ω :=
        (hu i).comp (h1.prod_mk h2) fun y hy => ⟨hy.1.2, hy.2⟩
      have h5 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω
          (fun y => f (Q.F.proj y)) Ω := hf.comp h2 fun y hy => hy.2
      have h6 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω
          (fun y => ψ i (u i (φ' i y) (Q.F.proj y)) (f (Q.F.proj y))) Ω :=
        (h i).2.2.2.1.comp (h4.prod_mk h5) fun y hy => ⟨hu1 i _ hy.1.2 _ hy.2, (hfV hy.2).1⟩
      refine ((h6.contMDiffAt (hΩ.mem_nhds hyΩ)).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hΩ.mem_nhds hyΩ] with y' hy'
      exact huT i y' hy'.1 hy'.2
    · let Ω : Set Q.T := O' j ∩ Q.F.proj ⁻¹' U
      have hΩ : IsOpen Ω := (hO' j).inter (hUo.preimage Q.F.proj_continuous)
      have hyΩ : y ∈ Ω := ⟨hj, hy.1⟩
      have h2 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω Q.F.proj Ω :=
        Q.hol.contMDiffOn
      have h5 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω
          (fun y => f (Q.F.proj y)) Ω := hf.comp h2 fun y hy => hy.2
      have h6 : ContMDiffOn 𝓘(ℂ, TotalModel g n)
          ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ω
          (fun y => ((f (Q.F.proj y), X' j y), Y' j y)) Ω :=
        (h5.prod_mk ((hX' j).mono inter_subset_left)).prod_mk ((hY' j).mono inter_subset_left)
      have h7 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (fun y => uN y j) Ω :=
        (hZhol j).comp h6 fun y hy => ⟨(hfV hy.2).2, (hbound' j y hy.1).1, (hbound' j y hy.1).2,
          (hprod' j y hy.1).trans (hτeq j _ hy.2).symm⟩
      refine ((h7.contMDiffAt (hΩ.mem_nhds hyΩ)).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hΩ.mem_nhds hyΩ] with y' hy'
      exact huN j y' hy'.1 hy'.2
  have hover : ∀ y, Q.F.proj y ∈ U0 → F.F.proj (uT y) = f (Q.F.proj y) := by
    intro y hy
    rcases hcovU0 y hy with ⟨i, hc⟩ | ⟨j, hj⟩
    · rw [huT i y hc hy.1]
      exact ((h i).2.2.2.2.1 _ (hu1 i _ hc.2 _ hy.1) _ (hfV hy.1).1).2.1
    · rw [huN j y hj hy.1]
      exact (hZu j y hj hy.1).2.1
  -- injectivity near a point of the central fibre
  have hloc : ∀ y, Q.F.proj y = c → ∃ Ω : Set Q.T, IsOpen Ω ∧ y ∈ Ω ∧ ∀ y1 ∈ Ω, ∀ y2 ∈ Ω,
      Q.F.proj y1 = Q.F.proj y2 → Q.F.proj y1 ∈ U0 → uT y1 = uT y2 → y1 = y2 := by
    intro y hy
    rcases hccov y hy with ⟨j, hj⟩ | ⟨i, hyW, hy2⟩
    · refine ⟨O' j, hO' j, hj, fun y1 h1 y2 h2 hp hU huv => ?_⟩
      have hU2 : Q.F.proj y2 ∈ U0 := hp ▸ hU
      rw [huN j y1 h1 hU.1, huN j y2 h2 hU2.1] at huv
      have a1 := hZu j y1 h1 hU.1
      have a2 := hZu j y2 h2 hU2.1
      exact hinj' j y1 h1 y2 h2 hp (by rw [← a1.2.2.1, ← a2.2.2.1, huv])
        (by rw [← a1.2.2.2, ← a2.2.2.2, huv])
    set z0 := φ' i y with hz0def
    have hz0 : z0 ∈ Metric.ball (0 : ℂ) (3/4) := h34 hy2
    let χ := chartAt (BaseModel g n) c
    set x0 := χ c with hx0
    let h0 : ℂ × BaseModel g n → ℂ := fun p => u i p.1 (χ.symm p.2) - p.1
    have hm : ContMDiffAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × BaseModel g n => u i p.1 (χ.symm p.2)) (z0, x0) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      have h1 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
          (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω
          (fun p : ℂ × BaseModel g n => (p.1, χ.symm p.2)) (z0, x0) := by
        refine contMDiffAt_fst.prod_mk ?_
        have hs : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω χ.symm x0 :=
          contMDiffOn_chart_symm.contMDiffAt
            (χ.open_target.mem_nhds (mem_chart_target _ c))
        exact hs.comp (z0, x0) contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
          (fun p : ℂ × Q.B => u i p.1 p.2) (z0, χ.symm x0) := by
        rw [show χ.symm x0 = c from χ.left_inv (mem_chart_source _ c)]
        exact (hu i).contMDiffAt ((Metric.isOpen_ball.prod hUo).mem_nhds ⟨hz0, hcU⟩)
      exact h2.comp (z0, x0) h1
    have hsm : ContDiffAt ℂ ω h0 (z0, x0) :=
      (contMDiffAt_iff_contDiffAt.1 hm).sub contDiffAt_fst
    have hsD := hsm.hasStrictFDerivAt (by exact le_top)
    set D := fderiv ℂ h0 (z0, x0) with hDdef
    have hD : ∀ w : ℂ, D (w, 0) = 0 := by
      have h1 := hsD.hasFDerivAt.comp z0 (hasFDerivAt_prod_mk_left (𝕜 := ℂ) z0 x0)
      have h2 : (fun z => h0 (z, x0)) =ᶠ[𝓝 z0] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz0] with z hz
        show u i z (χ.symm (χ c)) - z = 0
        rw [χ.left_inv (mem_chart_source _ c), huc i z hz, sub_self]
      have h3 := h1.unique ((hasFDerivAt_const (0 : ℂ) z0).congr_of_eventuallyEq h2)
      intro w
      exact DFunLike.congr_fun h3 w
    have hev := hsD.isLittleO.def (show (0 : ℝ) < 1/2 by norm_num)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let Ω : Set Q.T := (W' i ∩ φ' i ⁻¹' (Metric.ball z0 ε ∩ Metric.ball (0 : ℂ) (3/4))) ∩
      Q.F.proj ⁻¹' (χ.source ∩ χ ⁻¹' Metric.ball x0 ε)
    have hΩ : IsOpen Ω :=
      ((h' i).2.2.1.continuousOn.isOpen_inter_preimage (h' i).1
        (Metric.isOpen_ball.inter Metric.isOpen_ball)).inter
        ((χ.isOpen_inter_preimage Metric.isOpen_ball).preimage Q.F.proj_continuous)
    refine ⟨Ω, hΩ, ?_, ?_⟩
    · refine ⟨⟨hyW, Metric.mem_ball_self hε, hz0⟩, ?_⟩
      show Q.F.proj y ∈ χ.source ∩ χ ⁻¹' Metric.ball x0 ε
      rw [hy]
      exact ⟨mem_chart_source _ c, Metric.mem_ball_self hε⟩
    · intro y1 h1 y2 h2 hp hU huv
      have hU2 : Q.F.proj y2 ∈ U0 := hp ▸ hU
      have e1 := huT i y1 ⟨h1.1.1, h1.1.2.2⟩ hU.1
      have e2 := huT i y2 ⟨h2.1.1, h2.1.2.2⟩ hU2.1
      rw [← hp] at e2
      have ew : u i (φ' i y1) (Q.F.proj y1) = u i (φ' i y2) (Q.F.proj y1) := by
        have a1 := ((h i).2.2.2.2.1 _ (hu1 i _ h1.1.2.2 _ hU.1) _ (hfV hU.1).1).2.2
        have a2 := ((h i).2.2.2.2.1 (u i (φ' i y2) (Q.F.proj y1))
          (hu1 i _ h2.1.2.2 _ hU.1) _ (hfV hU.1).1).2.2
        rw [← a1, ← a2, ← e1, ← e2, huv]
      have ez : φ' i y1 = φ' i y2 := by
        have ht : Q.F.proj y1 ∈ χ.source ∧ χ (Q.F.proj y1) ∈ Metric.ball x0 ε := h1.2
        have hp1 : (((φ' i y1, χ (Q.F.proj y1)), (φ' i y2, χ (Q.F.proj y1))) :
            (ℂ × BaseModel g n) × (ℂ × BaseModel g n)) ∈ Metric.ball ((z0, x0), (z0, x0)) ε := by
          rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
          exact max_lt (max_lt h1.1.2.1 ht.2) (max_lt h2.1.2.1 ht.2)
        have key := hball _ hp1
        simp only at key
        have hd : ((φ' i y1, χ (Q.F.proj y1)) : ℂ × BaseModel g n) - (φ' i y2, χ (Q.F.proj y1))
            = (φ' i y1 - φ' i y2, 0) := by rw [Prod.mk_sub_mk, sub_self]
        have hh : h0 (φ' i y1, χ (Q.F.proj y1)) - h0 (φ' i y2, χ (Q.F.proj y1))
            = -(φ' i y1 - φ' i y2) := by
          show (u i (φ' i y1) (χ.symm (χ (Q.F.proj y1))) - φ' i y1)
            - (u i (φ' i y2) (χ.symm (χ (Q.F.proj y1))) - φ' i y2) = _
          rw [χ.left_inv ht.1, ew]
          ring
        rw [hd, hD, sub_zero, hh, norm_neg, Prod.norm_def, norm_zero,
          max_eq_left (norm_nonneg _)] at key
        have h00 : ‖φ' i y1 - φ' i y2‖ = 0 := by
          linarith [norm_nonneg (φ' i y1 - φ' i y2)]
        exact sub_eq_zero.1 (norm_eq_zero.1 h00)
      have r1 := hψ' i y1 h1.1.1
      have r2 := hψ' i y2 h2.1.1
      rw [← hp, ← ez] at r2
      exact r1.symm.trans r2
  -- injectivity on nearby fibres
  let Good : Set (Q.T × Q.T) := {p | Q.F.proj p.1 = Q.F.proj p.2 → Q.F.proj p.1 ∈ U0 →
    uT p.1 = uT p.2 → p.1 = p.2}
  have hcen : ∀ y1 y2 : Q.T, Q.F.proj y1 = c → (y1, y2) ∈ interior Good := by
    intro y1 y2 h1
    rw [mem_interior_iff_mem_nhds]
    by_cases h2 : Q.F.proj y2 = c
    · by_cases h12 : y1 = y2
      · obtain ⟨Ω, hΩ, hyΩ, hinjΩ⟩ := hloc y1 h1
        refine mem_of_superset ((hΩ.prod hΩ).mem_nhds ⟨hyΩ, h12 ▸ hyΩ⟩) ?_
        rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩
        exact hinjΩ a1 ha1 a2 ha2
      · have hne : uT y1 ≠ uT y2 := by
          intro huv
          obtain ⟨x1, hx1⟩ : ∃ x, (Q.realise c (e.hom x)).val = y1 := by
            refine ⟨e.hom.symm ((Q.realise c).symm ⟨y1, h1⟩), ?_⟩
            rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
          obtain ⟨x2, hx2⟩ : ∃ x, (Q.realise c (e.hom x)).val = y2 := by
            refine ⟨e.hom.symm ((Q.realise c).symm ⟨y2, h2⟩), ?_⟩
            rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
          rw [← hx1, ← hx2, hcentral, hcentral] at huv
          have h3 : x1 = x2 := (F.realise b).injective (Subtype.ext huv)
          exact h12 (by rw [← hx1, ← hx2, h3])
        obtain ⟨A, B, hA, hB, hAy, hBy, hAB⟩ := t2_separation hne
        have hUo' : IsOpen (Q.F.proj ⁻¹' U0) := hU0o.preimage Q.F.proj_continuous
        have m1 : y1 ∈ Q.F.proj ⁻¹' U0 := by rw [mem_preimage, h1]; exact hcU0
        have m2 : y2 ∈ Q.F.proj ⁻¹' U0 := by rw [mem_preimage, h2]; exact hcU0
        have c1 := (hsmooth.continuousOn.continuousAt (hUo'.mem_nhds m1)).preimage_mem_nhds
          (hA.mem_nhds hAy)
        have c2 := (hsmooth.continuousOn.continuousAt (hUo'.mem_nhds m2)).preimage_mem_nhds
          (hB.mem_nhds hBy)
        refine mem_of_superset (prod_mem_nhds c1 c2) ?_
        rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩ _ _ huv
        exact (Set.disjoint_left.1 hAB ha1 (huv ▸ ha2)).elim
    · have hne : c ≠ Q.F.proj y2 := fun hc => h2 hc.symm
      obtain ⟨A, B, hA, hB, hAy, hBy, hAB⟩ := t2_separation hne
      have c1 : Q.F.proj ⁻¹' A ∈ 𝓝 y1 :=
        (hA.preimage Q.F.proj_continuous).mem_nhds (by rw [mem_preimage, h1]; exact hAy)
      have c2 : Q.F.proj ⁻¹' B ∈ 𝓝 y2 := (hB.preimage Q.F.proj_continuous).mem_nhds hBy
      refine mem_of_superset (prod_mem_nhds c1 c2) ?_
      rintro ⟨a1, a2⟩ ⟨ha1, ha2⟩ hp
      have ha2' : Q.F.proj a1 ∈ B := by rw [hp]; exact ha2
      exact (Set.disjoint_left.1 hAB ha1 ha2').elim
  obtain ⟨N4, hN4o, hcN4, hinjN4⟩ : ∃ N : Set Q.B, IsOpen N ∧ c ∈ N ∧ ∀ y1 y2,
      Q.F.proj y1 = Q.F.proj y2 → Q.F.proj y1 ∈ N → Q.F.proj y1 ∈ U0 →
      uT y1 = uT y2 → y1 = y2 := by
    haveI : LocallyCompactSpace Q.B := ChartedSpace.locallyCompactSpace (BaseModel g n) Q.B
    obtain ⟨L, hL, hLn⟩ := exists_compact_mem_nhds c
    have hC : IsCompact ((Q.F.proj ⁻¹' L) ×ˢ (Q.F.proj ⁻¹' L) \ interior Good) :=
      ((Q.proper L hL).prod (Q.proper L hL)).diff isOpen_interior
    have hI := (hC.image (Q.F.proj_continuous.comp continuous_fst)).isClosed
    refine ⟨interior L \ (Q.F.proj ∘ Prod.fst) ''
        ((Q.F.proj ⁻¹' L) ×ˢ (Q.F.proj ⁻¹' L) \ interior Good), isOpen_interior.sdiff hI,
      ⟨mem_interior_iff_mem_nhds.2 hLn, ?_⟩, ?_⟩
    · rintro ⟨⟨y1, y2⟩, hy, h1⟩
      exact hy.2 (hcen y1 y2 h1)
    · intro y1 y2 hp hN hU huv
      have hG : (y1, y2) ∈ interior Good := by
        by_contra hG
        refine hN.2 ⟨(y1, y2), ⟨⟨?_, ?_⟩, hG⟩, rfl⟩
        · exact interior_subset (s := L) hN.1
        · show Q.F.proj y2 ∈ L
          rw [← hp]
          exact interior_subset (s := L) hN.1
      exact interior_subset (s := Good) hG hp hU huv
  let U' : Set Q.B := U0 ∩ N4
  have hU'o : IsOpen U' := hU0o.inter hN4o
  have hcU' : c ∈ U' := ⟨hcU0, hcN4⟩
  have hfib : ∀ a ∈ U', ∃ i : MarkedCurve.Iso (Q.obj a).val (F.obj (f a)).val,
      ∀ x, uT (Q.realise a x).val = (F.realise (f a) (i.hom x)).val := by
    intro a ha
    have haU0 : a ∈ U0 := ha.1
    have haU : a ∈ U := haU0.1
    have haV' : a ∈ V' := hUV' haU
    have hfaV : f a ∈ V := (hfV haU).1
    have hp : ∀ x, Q.F.proj (Q.realise a x).val = a := fun x => (Q.realise a x).2
    have hpU0 : ∀ x, Q.F.proj (Q.realise a x).val ∈ U0 := fun x => by rw [hp]; exact haU0
    have hmem : ∀ x, uT (Q.realise a x).val ∈ F.F.fibre (f a) := fun x => by
      show F.F.proj (uT (Q.realise a x).val) = f a
      rw [hover _ (hpU0 x), hp]
    let homf : (Q.obj a).val.curve.C → (F.obj (f a)).val.curve.C := fun x =>
      (F.realise (f a)).symm ⟨uT (Q.realise a x).val, hmem x⟩
    have hreal : ∀ x, (F.realise (f a) (homf x)).val = uT (Q.realise a x).val := fun x => by
      simp only [homf, Homeomorph.apply_symm_apply]
    have hinjT : ∀ y1 y2, Q.F.proj y1 = a → Q.F.proj y2 = a → uT y1 = uT y2 → y1 = y2 :=
      fun y1 y2 h1 h2 huv => hinjN4 y1 y2 (h1.trans h2.symm) (by rw [h1]; exact ha.2)
        (by rw [h1]; exact haU0) huv
    have hhom_inj : Function.Injective homf := by
      intro x1 x2 hx
      have huv : uT (Q.realise a x1).val = uT (Q.realise a x2).val := by
        rw [← hreal, ← hreal, hx]
      exact (Q.realise a).injective (Subtype.ext (hinjT _ _ (hp x1) (hp x2) huv))
    have hhom_cont : Continuous homf :=
      (F.realise (f a)).symm.continuous.comp (Continuous.subtype_mk
        (hsmooth.continuousOn.comp_continuous
          (continuous_subtype_val.comp (Q.realise a).continuous) hpU0) _)
    -- the image of the fibre is open and closed
    have hhom_surj : Function.Surjective homf := by
      haveI := (F.obj (f a)).val.curve.connected
      haveI := (Q.obj a).val.curve.connected
      haveI : T2Space (F.obj (f a)).val.curve.C := (F.realise (f a)).symm.t2Space
      have hcl : IsClosed (range homf) := by
        have h1 := isCompact_range
          (hhom_cont.comp (Q.obj a).val.curve.isQuotientMap.continuous)
        rw [(Q.obj a).val.curve.ν_surjective.range_comp] at h1
        exact h1.isClosed
      have hop : IsOpen (range homf) := by
        refine isOpen_iff_mem_nhds.2 ?_
        rintro _ ⟨x, rfl⟩
        have key : ∃ T : Set F.T, IsOpen T ∧ uT (Q.realise a x).val ∈ T ∧
            ∀ p ∈ T, F.F.proj p = f a → ∃ y, Q.F.proj y = a ∧ uT y = p := by
          rcases hcovU0 _ (hpU0 x) with ⟨i, hc⟩ | ⟨j, hj⟩
          · let k : ℂ → ℂ := fun z => u i z a
            have hk : ∀ z ∈ Metric.ball (0 : ℂ) (3/4), uT (ψ' i z a) = ψ i (k z) (f a) ∧
                Q.F.proj (ψ' i z a) = a ∧ φ' i (ψ' i z a) = z := by
              intro z hz
              have h2 := (h' i).2.2.2.2.1 z (h341 hz) a haV'
              have hc' : cov (ψ' i z a) i := ⟨h2.1, by rw [h2.2.2]; exact hz⟩
              have h3 := huT i _ hc' (by rw [h2.2.1]; exact haU)
              rw [h2.2.2, h2.2.1] at h3
              exact ⟨h3, h2.2.1, h2.2.2⟩
            have hkinj : InjOn k (Metric.ball (0 : ℂ) (3/4)) := by
              intro z1 h1 z2 h2 h12
              have e12 : uT (ψ' i z1 a) = uT (ψ' i z2 a) := by
                rw [(hk z1 h1).1, (hk z2 h2).1, h12]
              have h3 := hinjT _ _ (hk z1 h1).2.1 (hk z2 h2).2.1 e12
              rw [← (hk z1 h1).2.2, ← (hk z2 h2).2.2, h3]
            have hkan : AnalyticOnNhd ℂ k (Metric.ball (0 : ℂ) (3/4)) := by
              refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
              have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k (Metric.ball (0 : ℂ) (3/4)) :=
                (hu i).comp (contMDiffOn_id.prod_mk contMDiffOn_const) fun z hz => ⟨hz, haU⟩
              exact (contMDiffOn_iff_contDiffOn.1 h1).differentiableOn le_top
            rcases hkan.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | hopen
            · exfalso
              have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (3/4) := Metric.mem_ball_self (by norm_num)
              have h14 : (1/4 : ℂ) ∈ Metric.ball (0 : ℂ) (3/4) := by
                rw [mem_ball_zero_iff]
                norm_num
              have h3 := hkinj h00 h14 ((hw _ h00).trans (hw _ h14).symm)
              norm_num at h3
            · have hIm : IsOpen (k '' Metric.ball (0 : ℂ) (3/4)) :=
                hopen _ subset_rfl Metric.isOpen_ball
              have hz0 : φ' i (Q.realise a x).val ∈ Metric.ball (0 : ℂ) (3/4) := hc.2
              have hy0 : ψ' i (φ' i (Q.realise a x).val) a = (Q.realise a x).val := by
                have h1 := hψ' i _ hc.1
                rwa [hp] at h1
              refine ⟨W i ∩ φ i ⁻¹' (k '' Metric.ball (0 : ℂ) (3/4)),
                (h i).2.2.1.continuousOn.isOpen_inter_preimage (h i).1 hIm, ?_, ?_⟩
              · have e0 : uT (Q.realise a x).val
                    = ψ i (k (φ' i (Q.realise a x).val)) (f a) := by
                  have h1 := (hk _ hz0).1
                  rwa [hy0] at h1
                have h3 := (h i).2.2.2.2.1 (k (φ' i (Q.realise a x).val))
                  (hu1 i _ hz0 _ haU) (f a) hfaV
                rw [e0]
                exact ⟨h3.1, by rw [mem_preimage, h3.2.2]; exact mem_image_of_mem _ hz0⟩
              · rintro p ⟨hpW, z, hz, hkz⟩ hpf
                refine ⟨ψ' i z a, (hk z hz).2.1, ?_⟩
                rw [(hk z hz).1, hkz, ← hpf]
                exact ((h i).2.2.2.2.2 p hpW).2
          · refine ⟨O j, hO j, ?_, ?_⟩
            · rw [huN j _ hj (hpU0 x).1]
              exact (hZu j _ hj (hpU0 x).1).1
            · intro p hpO hpf
              have hb1 := hbound j p hpO
              have hxy : X j p * Y j p = τ' j a := by
                rw [hprod j p hpO, hpf, hτeq j a haU]
              obtain ⟨y', hy'O, hy'a, hX1, hY1⟩ := hsurj' j a (hUVn' haU) _ _ hb1.1 hb1.2 hxy
              have hy'U : Q.F.proj y' ∈ U := by rw [hy'a]; exact haU
              refine ⟨y', hy'a, ?_⟩
              rw [huN j y' hy'O hy'U]
              have a1 := hZu j y' hy'O hy'U
              exact hinj j _ a1.1 p hpO (by rw [a1.2.1, hy'a, hpf]) (a1.2.2.1.trans hX1)
                (a1.2.2.2.trans hY1)
        obtain ⟨T, hT, hxT, hTs⟩ := key
        have hnb : (fun x' => (F.realise (f a) x').val) ⁻¹' T ∈ 𝓝 (homf x) :=
          (continuous_subtype_val.comp (F.realise (f a)).continuous).continuousAt.preimage_mem_nhds
            (hT.mem_nhds (show (F.realise (f a) (homf x)).val ∈ T by rw [hreal]; exact hxT))
        refine mem_of_superset hnb fun x' hx' => ?_
        obtain ⟨y, hya, hyu⟩ := hTs _ hx' (F.realise (f a) x').2
        refine ⟨(Q.realise a).symm ⟨y, hya⟩, ?_⟩
        apply (F.realise (f a)).injective
        apply Subtype.ext
        rw [hreal, Homeomorph.apply_symm_apply]
        exact hyu
      exact range_eq_univ.1 (IsClopen.eq_univ ⟨hcl, hop⟩ (range_nonempty _))
    -- the lift to the normalizations
    let α : (Q.obj a).val.curve.N → F.T := fun z => uT (mu Q a z)
    have hmuU : ∀ z, Q.F.proj (mu Q a z) ∈ U0 := fun z => by rw [proj_mu]; exact haU0
    have hαsm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω α :=
      hsmooth.comp_contMDiff (contMDiff_mu Q a) hmuU
    have hαf : ∀ z, F.F.proj (α z) = f a := fun z => by
      show F.F.proj (uT (mu Q a z)) = f a
      rw [hover _ (hmuU z), proj_mu]
    have hα : ∀ z, ∃ w, mu F (f a) w = α z := fun z => mu_surj F (f a) (hαf z)
    choose L0 hL0 using hα
    have hαhom : ∀ z, α z = (F.realise (f a) (homf ((Q.obj a).val.curve.ν z))).val := fun z =>
      (hreal _).symm
    have hL0ν : ∀ z, (F.obj (f a)).val.curve.ν (L0 z) = homf ((Q.obj a).val.curve.ν z) := by
      intro z
      apply (F.realise (f a)).injective
      apply Subtype.ext
      rw [← hαhom]
      exact hL0 z
    let B : Set (Q.obj a).val.curve.N := {z | α z ∉ Sm F}
    have hB : B.Finite := by
      have h1 : ((F.obj (f a)).val.curve.ν '' (F.obj (f a)).val.curve.branchPoints).Finite :=
        (finite_branch F (f a)).image _
      refine (finite_preimage_ν (Q.obj a).val.curve (h1.preimage hhom_inj.injOn)).subset
        fun z hz => ?_
      refine ⟨L0 z, mem_branch F (f a) ?_, hL0ν z⟩
      rw [hL0]
      exact hz
    have hL0sm : ∀ z ∉ B, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω L0 z := by
      intro z hz
      have hsm : α z ∈ Sm F := not_not.1 hz
      obtain ⟨ℓ, hℓ, hev⟩ := exists_local_lift F (f a) α z (hαsm z)
        (Filter.Eventually.of_forall hαf) hsm
      refine hℓ.congr_of_eventuallyEq ?_
      have hopen : ∀ᶠ m' in 𝓝 z, α m' ∈ Sm F :=
        hαsm.continuous.continuousAt.preimage_mem_nhds (F.geom.open_smooth.mem_nhds hsm)
      filter_upwards [hev, hopen] with m' hm' hms
      exact mu_smooth_unique F (f a) (by rw [hL0]; exact hms) ((hL0 m').trans hm'.symm)
    have hfinF : ∀ p, (mu F (f a) ⁻¹' {p}).Finite := fun p =>
      finite_preimage_ν (F.obj (f a)).val.curve
        (S := (fun x => (F.realise (f a) x).val) ⁻¹' {p})
        (Set.Subsingleton.finite fun x hx y hy =>
          (F.realise (f a)).injective (Subtype.ext (hx.trans hy.symm)))
    obtain ⟨Φ, hΦsm, hΦ⟩ := exists_lift_extension hB L0 (mu F (f a)) α
      (contMDiff_mu F (f a)).continuous hαsm.continuous hfinF hL0sm (fun z _ => hL0 z)
    have hΦν : ∀ z, (F.obj (f a)).val.curve.ν (Φ z) = homf ((Q.obj a).val.curve.ν z) := by
      intro z
      apply (F.realise (f a)).injective
      apply Subtype.ext
      exact (hΦ z).trans (hαhom z)
    have hQbr := finite_branch Q a
    have hΦopen : ∀ z, 𝓝 (Φ z) ≤ Filter.map Φ (𝓝 z) := by
      intro z
      refine nhds_le_map_of_injOn Φ hΦsm z
        (S := ((Q.obj a).val.curve.branchPoints \ {z})ᶜ)
        ((hQbr.subset diff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
        fun x hx x' hx' hxx => ?_
      have hν : (Q.obj a).val.curve.ν x = (Q.obj a).val.curve.ν x' :=
        hhom_inj (by rw [← hΦν, ← hΦν, hxx])
      by_contra hne
      have h1 : x = z := by_contra fun h => hx ⟨⟨x', hne, hν⟩, h⟩
      have h2 : x' = z := by_contra fun h => hx' ⟨⟨x, Ne.symm hne, hν.symm⟩, h⟩
      exact hne (h1.trans h2.symm)
    have hΦinj : Function.Injective Φ := by
      intro z1 z2 h12
      by_contra hne
      obtain ⟨A1, A2, hA1, hA2, h1, h2, hd⟩ := t2_separation hne
      have m1 : Φ '' A1 ∈ 𝓝 (Φ z1) := hΦopen z1 (image_mem_map (hA1.mem_nhds h1))
      have m2 : Φ '' A2 ∈ 𝓝 (Φ z1) := by
        rw [h12]
        exact hΦopen z2 (image_mem_map (hA2.mem_nhds h2))
      have := neBot_punctured (Φ z1)
      have hbad : ∀ᶠ w in 𝓝[≠] (Φ z1), w ∉ Φ '' (Q.obj a).val.curve.branchPoints :=
        eventually_punctured_not_mem (hQbr.image _) _
      have hboth : ∀ᶠ w in 𝓝 (Φ z1), w ∈ Φ '' A1 ∧ w ∈ Φ '' A2 := Filter.Eventually.and m1 m2
      obtain ⟨w, ⟨⟨x1, hx1, e1⟩, x2, hx2, e2⟩, hw⟩ :=
        ((eventually_nhdsWithin_of_eventually_nhds hboth).and hbad).exists
      have hx12 : x1 ≠ x2 := fun h => Set.disjoint_left.1 hd hx1 (h ▸ hx2)
      have hν : (Q.obj a).val.curve.ν x1 = (Q.obj a).val.curve.ν x2 :=
        hhom_inj (by rw [← hΦν, ← hΦν, e1, e2])
      exact hw ⟨x1, ⟨x2, hx12, hν⟩, e1⟩
    have hΦsurj : Function.Surjective Φ := by
      have hcl : IsClosed (range Φ) := (isCompact_range hΦsm.continuous).isClosed
      have hsub : ((F.obj (f a)).val.curve.branchPoints)ᶜ ⊆ range Φ := by
        intro w hw
        obtain ⟨x, hx⟩ := hhom_surj ((F.obj (f a)).val.curve.ν w)
        obtain ⟨z, rfl⟩ := (Q.obj a).val.curve.ν_surjective x
        have hν : (F.obj (f a)).val.curve.ν w = (F.obj (f a)).val.curve.ν (Φ z) := by
          rw [hΦν, hx]
        exact ⟨z, by_contra fun h => hw ⟨Φ z, Ne.symm h, hν⟩⟩
      have h1 := closure_minimal hsub hcl
      rw [(dense_compl_finite (finite_branch F (f a))).closure_eq] at h1
      exact range_eq_univ.1 (univ_subset_iff.1 h1)
    let H : (Q.obj a).val.curve.N ≃ₜ (F.obj (f a)).val.curve.N :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩) hΦsm.continuous
    have hHsm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H := hΦsm
    let lift : (Q.obj a).val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (F.obj (f a)).val.curve.N :=
      { toEquiv := H.toEquiv
        contMDiff_toFun := hHsm
        contMDiff_invFun := contMDiff_symm_of_holomorphic H hHsm }
    refine ⟨{ lift := lift
              hom := Equiv.ofBijective homf ⟨hhom_inj, hhom_surj⟩
              hom_ν := fun z => (hΦν z).symm
              hom_mark := ?_ }, fun x => (hreal x).symm⟩
    intro k
    show homf ((Q.obj a).val.mark k) = (F.obj (f a)).val.mark k
    obtain ⟨i, hi, hi', -⟩ := hmarks k
    apply (F.realise (f a)).injective
    apply Subtype.ext
    rw [hreal, F.mark, Q.mark]
    have h2 := (h' i).2.2.2.2.1 0 (Metric.mem_ball_self one_pos) a haV'
    have hc : cov (Q.F.mark k a) i := by
      rw [← hi' a haV']
      exact ⟨h2.1, by rw [h2.2.2]; exact Metric.mem_ball_self (by norm_num)⟩
    have hpm : Q.F.proj (Q.F.mark k a) = a := Q.F.mark_section k a
    rw [huT i _ hc (by rw [hpm]; exact haU), hpm, ← hi' a haV', h2.2.2, hu0 k i hi hi' a haU,
      hi (f a) hfaV]
  have hU'U0 : U' ⊆ U0 := inter_subset_left
  exact ⟨{ U := U'
           isOpen := hU'o
           mem := hcU'
           f := f
           u := uT
           base_eq := hfc
           holBase := hf.mono fun a ha => (hU'U0 ha).1
           holTotal := hsmooth.mono (preimage_mono hU'U0)
           over := fun z hz => hover z (hU'U0 hz)
           fibre := hfib
           central := hcentral }⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

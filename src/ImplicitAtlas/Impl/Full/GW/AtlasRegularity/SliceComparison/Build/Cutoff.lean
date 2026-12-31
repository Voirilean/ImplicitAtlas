import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth compactly supported cutoff on a product of manifolds

Constructs a smooth real-valued bump function on `M₁ × (Fin N → M₂)` equal to `1`
near a center `(b₀, t₀)` and with compact topological support inside a prescribed
open neighbourhood `W`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

/-- Coordinate evaluation on a finite product manifold is smooth. -/
theorem contMDiff_pi_eval {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (j : ι) :
    ContMDiff (ModelWithCorners.pi (fun _ : ι => 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun f : ι → M => f j) := by
  let Ipi := ModelWithCorners.pi (fun _ : ι => 𝓘(ℝ, E))
  intro f
  rw [contMDiffAt_iff]
  refine ⟨(continuous_apply j).continuousAt, ?_⟩
  have hproj : ContDiffWithinAt ℝ ∞ (fun x : ι → E => x j)
      (Set.range Ipi) (extChartAt Ipi f f) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) j).contDiff.contDiffWithinAt
  have hval : (extChartAt 𝓘(ℝ, E) (f j)) (((extChartAt Ipi f).symm (extChartAt Ipi f f)) j) =
      (extChartAt Ipi f f) j := by
    have hinv : (extChartAt Ipi f).symm (extChartAt Ipi f f) = f :=
      (extChartAt Ipi f).left_inv (mem_extChartAt_source f)
    rw [hinv]
    rfl
  refine hproj.congr_of_eventuallyEq ?_ hval
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := Ipi) (x := f)] with x hx
  have hx' : x ∈ (chartAt (ModelPi (fun _ : ι => E)) f).target := by
    simpa [extChartAt, Ipi] using hx.2
  have hinv : (chartAt (ModelPi (fun _ : ι => E)) f)
      ((chartAt (ModelPi (fun _ : ι => E)) f).symm x) = x :=
    (chartAt (ModelPi (fun _ : ι => E)) f).right_inv hx'
  exact congrFun hinv j

/-- Reindexing coordinates on a finite product manifold is smooth. -/
theorem contMDiff_pi_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (σ : ι₂ → ι₁) :
    ContMDiff (ModelWithCorners.pi (fun _ : ι₁ => 𝓘(ℝ, E)))
      (ModelWithCorners.pi (fun _ : ι₂ => 𝓘(ℝ, E))) ∞
      (fun f : ι₁ → M => fun j : ι₂ => f (σ j)) := by
  let I₁ := ModelWithCorners.pi (fun _ : ι₁ => 𝓘(ℝ, E))
  let I₂ := ModelWithCorners.pi (fun _ : ι₂ => 𝓘(ℝ, E))
  intro f
  rw [contMDiffAt_iff]
  refine ⟨(continuous_pi fun j => continuous_apply (σ j)).continuousAt, ?_⟩
  have hlin : ContDiffWithinAt ℝ ∞ (fun x : ι₁ → E => fun j : ι₂ => x (σ j))
      (Set.range I₁) (extChartAt I₁ f f) :=
    (contDiff_pi.mpr fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₁ => E) (σ j)).contDiff).contDiffWithinAt
  have hval : (extChartAt I₂ (fun j => f (σ j)))
      (fun j => ((extChartAt I₁ f).symm (extChartAt I₁ f f)) (σ j)) =
      fun j => (extChartAt I₁ f f) (σ j) := by
    have hinv : (extChartAt I₁ f).symm (extChartAt I₁ f f) = f :=
      (extChartAt I₁ f).left_inv (mem_extChartAt_source f)
    rw [hinv]
    rfl
  refine hlin.congr_of_eventuallyEq ?_ hval
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I₁) (x := f)] with x hx
  have hx' : x ∈ (chartAt (ModelPi (fun _ : ι₁ => E)) f).target := by
    simpa [extChartAt, I₁] using hx.2
  have hinv : (chartAt (ModelPi (fun _ : ι₁ => E)) f)
      ((chartAt (ModelPi (fun _ : ι₁ => E)) f).symm x) = x :=
    (chartAt (ModelPi (fun _ : ι₁ => E)) f).right_inv hx'
  funext j
  exact congrFun hinv (σ j)

/-- Pointwise multiplication of smooth real-valued functions on a manifold is smooth. -/
theorem contMDiff_real_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f x * g x) := by
  intro x
  have hfx := (contMDiffAt_iff.mp (hf x))
  have hgx := (contMDiffAt_iff.mp (hg x))
  rw [contMDiffAt_iff]
  refine ⟨hfx.1.mul hgx.1, ?_⟩
  simpa [Function.comp_def, extChartAt] using hfx.2.mul hgx.2

/-- Smooth compactly supported cutoff on a single finite-dimensional real manifold. -/
theorem exists_manifold_cutoff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (x₀ : M) {W : Set M} (hW : IsOpen W) (hx₀ : x₀ ∈ W) :
    ∃ χ : M → ℝ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ᶠ x in 𝓝 x₀, χ x = 1) ∧
      IsCompact (tsupport χ) ∧
      tsupport χ ⊆ W := by
  classical
  let e := chartAt E x₀
  have hx_src : x₀ ∈ e.source := mem_chart_source E x₀
  let d := Module.finrank ℝ E
  let eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm).toContinuousLinearEquiv
  let z₀ : EuclideanSpace ℝ (Fin d) := eE (e x₀)
  let V : Set (EuclideanSpace ℝ (Fin d)) := eE.symm ⁻¹' (e.target ∩ e.symm ⁻¹' W)
  have hV_open : IsOpen V :=
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target hW).preimage eE.symm.continuous
  have hz₀_mem : z₀ ∈ V := by
    refine ⟨?_, ?_⟩
    · simpa [z₀] using e.map_source hx_src
    · simpa [z₀, e.left_inv hx_src] using hx₀
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀_mem
  let R : ℝ := r / 2
  have hR_pos : 0 < R := half_pos hr_pos
  have hcb_sub : Metric.closedBall z₀ R ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  let b : ContDiffBump z₀ := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  let χ : M → ℝ := fun x => if x ∈ e.source then b (eE (e x)) else 0
  let K : Set M := (fun z => e.symm (eE.symm z)) '' Metric.closedBall z₀ R
  have hK_compact : IsCompact K := by
    have hc : ContinuousOn (fun z => e.symm (eE.symm z)) (Metric.closedBall z₀ R) :=
      e.continuousOn_symm.comp eE.symm.continuous.continuousOn fun z hz => (hcb_sub hz).1
    exact (isCompact_closedBall z₀ R).image_of_continuousOn hc
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_sub_src : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hcb_sub hz).1
  have hK_sub_W : K ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hcb_sub hz).2
  have hsupp_sub : Function.support χ ⊆ K := by
    intro x hx
    by_cases hxs : x ∈ e.source
    · have hbx : b (eE (e x)) ≠ 0 := by simpa [χ, hxs] using hx
      have hball_mem : eE (e x) ∈ Metric.ball z₀ R := by
        rw [← b.support_eq]
        exact hbx
      refine ⟨eE (e x), Metric.ball_subset_closedBall hball_mem, ?_⟩
      simp [e.left_inv hxs]
    · simp [χ, hxs] at hx
  have htsupp_sub_K : tsupport χ ⊆ K := closure_minimal hsupp_sub hK_closed
  have htsupp_compact : IsCompact (tsupport χ) :=
    hK_compact.of_isClosed_subset isClosed_closure htsupp_sub_K
  have htsupp_sub_W : tsupport χ ⊆ W := htsupp_sub_K.trans hK_sub_W
  have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ := by
    intro x
    by_cases hxs : x ∈ e.source
    · have he_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e x :=
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).contMDiffAt (e.open_source.mem_nhds hxs)
      have hb_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => b (eE (e y))) x :=
        (b.contDiff.comp eE.contDiff).contMDiff.contMDiffAt.comp x he_sm
      exact hb_sm.congr_of_eventuallyEq
        (Filter.eventually_of_mem (e.open_source.mem_nhds hxs) fun z hz => by simp [χ, hz])
    · have hx_notK : x ∉ K := fun h => hxs (hK_sub_src h)
      have h0 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) x := contMDiffAt_const
      refine h0.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hx_notK) fun z hz => ?_)
      by_contra hne
      exact hz (hsupp_sub hne)
  have hev : ∀ᶠ x in 𝓝 x₀, χ x = 1 := by
    have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ e.source := e.open_source.mem_nhds hx_src
    have h2 : ∀ᶠ x in 𝓝 x₀, eE (e x) ∈ Metric.closedBall z₀ (R / 2) :=
      (eE.continuous.continuousAt.comp (e.continuousAt hx_src)).preimage_mem_nhds
        (Metric.closedBall_mem_nhds z₀ (half_pos hR_pos))
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [χ, if_pos hx1]
    exact b.one_of_mem_closedBall hx2
  exact ⟨χ, hsmooth, hev, htsupp_compact, htsupp_sub_W⟩

/-- Smooth compactly supported cutoff on `M₁ × (Fin N → M₂)`. -/
theorem exists_prod_pi_cutoff
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E₁ M₁]
    [IsManifold 𝓘(ℝ, E₁) ∞ M₁]
    {M₂ : Type*} [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace E₂ M₂]
    [IsManifold 𝓘(ℝ, E₂) ∞ M₂]
    {N : ℕ} (b₀ : M₁) (t₀ : Fin N → M₂)
    {W : Set (M₁ × (Fin N → M₂))} (hW : IsOpen W) (hmem : (b₀, t₀) ∈ W) :
    ∃ χ : M₁ × (Fin N → M₂) → ℝ,
      ContMDiff (𝓘(ℝ, E₁).prod (ModelWithCorners.pi (fun _ : Fin N => 𝓘(ℝ, E₂))))
        𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ᶠ q in 𝓝 (b₀, t₀), χ q = 1) ∧
      IsCompact (tsupport χ) ∧
      tsupport χ ⊆ W := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hb₀U₁, ht₀U₂, hU_sub⟩ :=
    isOpen_prod_iff.mp hW b₀ t₀ hmem
  obtain ⟨I, u, hu_prop, hu_sub⟩ := isOpen_pi_iff.mp hU₂ t₀ ht₀U₂
  let Uj : Fin N → Set M₂ := fun j => if j ∈ I then u j else Set.univ
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j => by
    by_cases hj : j ∈ I <;> simp [Uj, hj, isOpen_univ]
    exact (hu_prop j hj).1
  have ht₀_Uj : ∀ j, t₀ j ∈ Uj j := fun j => by
    by_cases hj : j ∈ I <;> simp [Uj, hj]
    exact (hu_prop j hj).2
  have hUj_sub : Set.pi Set.univ Uj ⊆ U₂ := by
    intro t ht
    apply hu_sub
    intro j hj
    have htj := ht j (mem_univ j)
    dsimp only [Uj] at htj
    rw [Finset.mem_coe] at hj
    rwa [if_pos hj] at htj
  obtain ⟨χ₁, hχ₁_sm, hχ₁_ev, hχ₁_cpt, hχ₁_sub⟩ := exists_manifold_cutoff (E := E₁) b₀ hU₁ hb₀U₁
  choose χ₂ hχ₂_sm hχ₂_ev hχ₂_cpt hχ₂_sub using
    fun j => exists_manifold_cutoff (E := E₂) (t₀ j) (hUj_open j) (ht₀_Uj j)
  let IM := 𝓘(ℝ, E₁).prod (ModelWithCorners.pi (fun _ : Fin N => 𝓘(ℝ, E₂)))
  let χ : M₁ × (Fin N → M₂) → ℝ := fun q => χ₁ q.1 * ∏ j : Fin N, χ₂ j (q.2 j)
  have hχ_sm : ContMDiff IM 𝓘(ℝ, ℝ) ∞ χ := by
    have h1 : ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun q : M₁ × (Fin N → M₂) => χ₁ q.1) :=
      hχ₁_sm.comp contMDiff_fst
    have h2 : ContMDiff IM 𝓘(ℝ, ℝ) ∞
        (fun q : M₁ × (Fin N → M₂) => ∏ j : Fin N, χ₂ j (q.2 j)) := by
      have hterm : ∀ j : Fin N,
          ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun q : M₁ × (Fin N → M₂) => χ₂ j (q.2 j)) := fun j =>
        (hχ₂_sm j).comp ((contMDiff_pi_eval j).comp contMDiff_snd)
      classical
      have hfin : ∀ s : Finset (Fin N),
          ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun q : M₁ × (Fin N → M₂) => ∏ j ∈ s, χ₂ j (q.2 j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contMDiff_const
        | @insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact contMDiff_real_mul (hterm a) ih
      exact hfin Finset.univ
    exact contMDiff_real_mul h1 h2
  have hχ_ev : ∀ᶠ q in 𝓝 (b₀, t₀), χ q = 1 := by
    have h1 : ∀ᶠ q : M₁ × (Fin N → M₂) in 𝓝 (b₀, t₀), χ₁ q.1 = 1 :=
      (continuous_fst.continuousAt (x := (b₀, t₀))).eventually hχ₁_ev
    have h2 : ∀ j : Fin N, ∀ᶠ q : M₁ × (Fin N → M₂) in 𝓝 (b₀, t₀), χ₂ j (q.2 j) = 1 :=
      fun j => (((continuous_apply j).comp continuous_snd).continuousAt (x := (b₀, t₀))).eventually
        (hχ₂_ev j)
    have h2all : ∀ᶠ q : M₁ × (Fin N → M₂) in 𝓝 (b₀, t₀), ∀ j : Fin N, χ₂ j (q.2 j) = 1 :=
      Filter.eventually_all.mpr h2
    filter_upwards [h1, h2all] with q hq1 hq2
    simp [χ, hq1, hq2]
  let K : Set (M₁ × (Fin N → M₂)) := tsupport χ₁ ×ˢ Set.pi Set.univ (fun j => tsupport (χ₂ j))
  have hK_cpt : IsCompact K := hχ₁_cpt.prod (isCompact_univ_pi hχ₂_cpt)
  have hsupp_sub : Function.support χ ⊆ K := by
    intro q hq
    have hne : χ₁ q.1 * ∏ j : Fin N, χ₂ j (q.2 j) ≠ 0 := hq
    refine ⟨subset_tsupport χ₁ (left_ne_zero_of_mul hne), fun j _ => ?_⟩
    have hprod_ne : ∏ j : Fin N, χ₂ j (q.2 j) ≠ 0 := right_ne_zero_of_mul hne
    have hj_ne : χ₂ j (q.2 j) ≠ 0 := fun h0 => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    exact subset_tsupport (χ₂ j) hj_ne
  have htsupp_sub_K : tsupport χ ⊆ K := closure_minimal hsupp_sub hK_cpt.isClosed
  have hK_sub_W : K ⊆ W := by
    intro q hq
    exact hU_sub ⟨hχ₁_sub hq.1, hUj_sub fun j _ => hχ₂_sub j (hq.2 j (mem_univ j))⟩
  exact ⟨χ, hχ_sm, hχ_ev,
    hK_cpt.of_isClosed_subset isClosed_closure htsupp_sub_K,
    htsupp_sub_K.trans hK_sub_W⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

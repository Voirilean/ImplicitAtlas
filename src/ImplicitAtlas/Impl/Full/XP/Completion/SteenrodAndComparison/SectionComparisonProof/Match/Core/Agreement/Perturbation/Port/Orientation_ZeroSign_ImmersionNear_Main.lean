import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import VirtualFundamentalClass.Specs.ZeroChartLocalEquation

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen
open Filter
set_option maxHeartbeats 1000000

theorem zero_chart_immersion_near :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (s : Sec n r E) (d : ℕ), d + r = n →
    regular s → ∀ (x : ↥(zeros s)) (φ : PartialHomeomorph (Rn d) ↥(zeros s)) (a : ℚ),
      zeroChart oB oE s x φ a →
    ∃ V : Set (Rn d), IsOpen V ∧ 0 ∈ V ∧ V ⊆ φ.source ∧
      (∀ p ∈ V, (φ p).val ∈ (chartAt (Rn n) x.val).source ∧
        Function.Injective (fderiv ℝ (fun y => chartAt (Rn n) x.val (φ y).val) p) ∧
        LinearMap.range (fderiv ℝ (fun y => chartAt (Rn n) x.val (φ y).val) p).toLinearMap =
          LinearMap.ker (fderiv ℝ (localEq s x.val) (chartAt (Rn n) x.val (φ p).val)).toLinearMap) ∧
      ContinuousAt (fun p => fderiv ℝ (fun y => chartAt (Rn n) x.val (φ y).val) p) 0 ∧
      ContinuousAt (fun p => fderiv ℝ (localEq s x.val) (chartAt (Rn n) x.val (φ p).val)) 0 :=
  by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE s d hd hreg x φ a hφ
  obtain ⟨h0, hx, hsm, hinj, _⟩ := hφ
  let c := chartAt (Rn n) x.val
  let g := fun p => (φ p).val
  let ψ := fun p => c (g p)
  let F := localEq s x.val
  have hg0 : g 0 = x.val := congrArg Subtype.val hx
  have hψ0 : ψ 0 = c x.val := congrArg c hg0
  have hsource : ∀ᶠ p in 𝓝 (0 : Rn d), p ∈ φ.source := φ.open_source.mem_nhds h0
  have hg (p) (hp : p ∈ φ.source) : ContMDiffAt 𝓘(ℝ, Rn d) 𝓘(ℝ, Rn n) ∞ g p :=
    hsm.contMDiffAt (φ.open_source.mem_nhds hp)
  have hchart : ∀ᶠ p in 𝓝 (0 : Rn d), g p ∈ c.source :=
    (hg 0 h0).continuousAt.eventually (c.open_source.eventually_mem (by
      rw [hg0]; exact mem_chart_source _ _))
  have hψ : ∀ᶠ p in 𝓝 (0 : Rn d), ContDiffAt ℝ ∞ ψ p := by
    filter_upwards [hsource, hchart] with p hp hc
    have hch : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c (g p) :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
    exact (hch.comp p (hg p hp)).contDiffAt
  have hF : ∀ᶠ u in 𝓝 (ψ 0), ContDiffAt ℝ ∞ F u ∧ (F u = 0 ↔ c.symm u ∈ zeros s) := by
    rw [hψ0]
    exact localEq_eventually s x
  have hcomp := hψ.self_of_nhds.continuousAt.eventually hF
  have hz : ∀ᶠ p in 𝓝 (0 : Rn d), F (ψ p) = 0 := by
    filter_upwards [hchart, hcomp] with p hp he
    apply he.2.mpr
    change c.symm (c (g p)) ∈ zeros s
    rw [c.left_inv hp]
    exact (φ p).property
  let L := fun p => fderiv ℝ F (ψ p)
  have hA : ContinuousAt (fderiv ℝ ψ) 0 :=
    (hψ.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
  have hL : ContinuousAt L 0 :=
    (hF.self_of_nhds.1.fderiv_right (m := 0) (by simp)).continuousAt.comp
      hψ.self_of_nhds.continuousAt
  have hi : ∀ᶠ p in 𝓝 (0 : Rn d), Function.Injective (fderiv ℝ ψ p) :=
    hA.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hinj)
  -- Preserve surjectivity by testing on a fixed right inverse at the origin.
  have hsur : Function.Surjective (L 0) := by
    change Function.Surjective (fderiv ℝ F (ψ 0))
    rw [hψ0]
    exact hreg x.val x.property
  obtain ⟨R, hR⟩ := (L 0).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsur)
  let T := R.toContinuousLinearMap
  have hcont : ContinuousAt (fun p => (L p).comp T) 0 :=
    ((ContinuousLinearMap.compL ℝ (Rn r) (Rn n) (Rn r)).flip T).continuous.continuousAt.comp hL
  have hunit : IsUnit ((L 0).comp T) := by
    have he : (L 0).comp T = 1 := by
      ext1 z
      exact DFunLike.congr_fun hR z
    rw [he]
    exact isUnit_one
  have hu : ∀ᶠ p in 𝓝 (0 : Rn d), IsUnit ((L p).comp T) :=
    hcont.eventually (Units.isOpen.eventually_mem hunit)
  have hall : ∀ᶠ p in 𝓝 (0 : Rn d), p ∈ φ.source ∧ g p ∈ c.source ∧
      Function.Injective (fderiv ℝ ψ p) ∧
      LinearMap.range (fderiv ℝ ψ p).toLinearMap = LinearMap.ker (L p).toLinearMap := by
    filter_upwards [hsource, hchart, hi, hu, hψ, hcomp, hz.eventually_nhds]
      with p hp hc hI hU hψp hFp hzp
    refine ⟨hp, hc, hI, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
    · have he : F ∘ ψ =ᶠ[𝓝 p] (fun _ => (0 : Rn r)) := hzp
      have hZ := he.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp p (hFp.1.differentiableAt (by simp))
        (hψp.differentiableAt (by simp)), fderiv_const] at hZ
      rintro _ ⟨z, rfl⟩
      exact DFunLike.congr_fun hZ z
    · have htop : LinearMap.range (L p).toLinearMap = ⊤ := by
        apply LinearMap.range_eq_top.mpr
        intro u
        obtain ⟨z, hz'⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hU).2 u
        exact ⟨T z, hz'⟩
      have hrank := (L p).toLinearMap.finrank_range_add_finrank_ker
      rw [htop, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrank
      rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ ψ p).toLinearMap) hI,
        finrank_euclideanSpace_fin]
      omega
  obtain ⟨V, hV, ho, hzero⟩ := mem_nhds_iff.mp hall
  exact ⟨V, ho, hzero, fun _ hp => (hV hp).1, fun _ hp => (hV hp).2, hA, hL⟩

end XT3PertGen
end

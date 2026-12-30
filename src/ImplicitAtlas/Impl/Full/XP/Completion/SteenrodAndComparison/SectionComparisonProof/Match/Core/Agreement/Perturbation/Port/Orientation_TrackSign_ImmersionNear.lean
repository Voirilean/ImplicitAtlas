import VirtualFundamentalClass.Specs.VirtualFundamentalClass

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
open Filter
noncomputable section
namespace XT3PertGen

set_option maxHeartbeats 1800000 in
theorem track_chart_immersion_near :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (s : Sec n r E) (P : ℝ → Sec n r E) (d : ℕ), d + r = n →
    ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Rn n)) ((𝓘(ℝ, Rn n)).prod 𝓘(ℝ, Rn r)) ∞
      (fun z : ℝ × B => TotalSpace.mk' (Rn r) z.2 (P z.1 z.2)) →
    ∀ (x : ↥(track s P)), Function.Surjective (familyD s P x.val.1 x.val.2) →
    ∀ (φ : PartialHomeomorph (Rn (d+1)) ↥(track s P)),
      0 ∈ φ.source → φ 0 = x →
      ContMDiffOn 𝓘(ℝ, Rn (d+1)) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Rn n)) ∞ (fun y => (φ y).val) φ.source →
      Function.Injective
        (fderiv ℝ (fun y => ((φ y).val.1, chartAt (Rn n) x.val.2 (φ y).val.2)) 0) →
    ∃ V : Set (Rn (d+1)), IsOpen V ∧ 0 ∈ V ∧ V ⊆ φ.source ∧
      (∀ p ∈ V, (φ p).val.2 ∈ (chartAt (Rn n) x.val.2).source ∧
        Function.Injective
          (fderiv ℝ (fun y => ((φ y).val.1, chartAt (Rn n) x.val.2 (φ y).val.2)) p) ∧
        LinearMap.range
            (fderiv ℝ (fun y => ((φ y).val.1, chartAt (Rn n) x.val.2 (φ y).val.2)) p).toLinearMap =
          LinearMap.ker (fderiv ℝ (fun u : ℝ × Rn n => (trivializationAt (Rn r) E x.val.2 (TotalSpace.mk' (Rn r) ((chartAt (Rn n) x.val.2).symm u.2) ((s + P u.1) ((chartAt (Rn n) x.val.2).symm u.2)))).2)
            ((φ p).val.1, chartAt (Rn n) x.val.2 (φ p).val.2)).toLinearMap) ∧
      ContinuousAt
        (fun p => fderiv ℝ (fun y => ((φ y).val.1, chartAt (Rn n) x.val.2 (φ y).val.2)) p) 0 ∧
      ContinuousAt
        (fun p => fderiv ℝ (fun u : ℝ × Rn n => (trivializationAt (Rn r) E x.val.2 (TotalSpace.mk' (Rn r) ((chartAt (Rn n) x.val.2).symm u.2) ((s + P u.1) ((chartAt (Rn n) x.val.2).symm u.2)))).2)
          ((φ p).val.1, chartAt (Rn n) x.val.2 (φ p).val.2)) 0 :=
by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ s P d hd hP x hsur₀ φ h0 hx hsm hinj
  let c := chartAt (Rn n) x.val.2
  let u₀ := (x.val.1, c x.val.2)
  let γ := fun p => (φ p).val
  let ψ := fun p => ((γ p).1, c (γ p).2)
  have hγ0 : γ 0 = x.val := congrArg Subtype.val hx
  have hψ0 : ψ 0 = u₀ := by simp only [ψ, hγ0, u₀]
  have hsource : ∀ᶠ p in 𝓝 (0 : Rn (d+1)), p ∈ φ.source := φ.open_source.mem_nhds h0
  have hγ (p) (hp : p ∈ φ.source) :
      ContMDiffAt 𝓘(ℝ, Rn (d+1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Rn n)) ∞ γ p :=
    hsm.contMDiffAt (φ.open_source.mem_nhds hp)
  have hchart : ∀ᶠ p in 𝓝 (0 : Rn (d+1)), (γ p).2 ∈ c.source :=
    (hγ 0 h0).continuousAt.snd.eventually (c.open_source.eventually_mem (by
      change (γ 0).2 ∈ c.source; rw [hγ0]; exact mem_chart_source _ _))
  have hψ : ∀ᶠ p in 𝓝 (0 : Rn (d+1)), ContDiffAt ℝ ∞ ψ p := by
    filter_upwards [hsource, hchart] with p hp hc
    have hch : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c (γ p).2 :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
    exact (hγ p hp).fst.contDiffAt.prod (hch.comp p (hγ p hp).snd).contDiffAt
  -- The equation is smooth on the ambient product, including at the two end times.
  let e := trivializationAt (Rn r) E x.val.2
  let σ := fun z : ℝ × B => TotalSpace.mk' (Rn r) z.2 (s z.2)
  let pert := fun z : ℝ × B => TotalSpace.mk' (Rn r) z.2 (P z.1 z.2)
  let g := fun u : ℝ × Rn n => (u.1, c.symm u.2)
  let F := fun u : ℝ × Rn n =>
    (e (TotalSpace.mk' (Rn r) (c.symm u.2) ((s + P u.1) (c.symm u.2)))).2
  have hx : x.val.2 ∈ c.source := mem_chart_source _ _
  have hu : u₀.2 ∈ c.target := c.map_source hx
  have he : x.val.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hzero (t : ℝ) (y : B) (hy : y ∈ e.baseSet) :
      (e (TotalSpace.mk' (Rn r) y ((s + P t) y))).2 = 0 ↔ (s + P t) y = 0 :=
    (e.continuousLinearEquivAt ℝ y hy).map_eq_zero_iff
  have hc : Filter.Tendsto c.symm (𝓝 u₀.2) (𝓝 x.val.2) := by
    simpa only [u₀, c.left_inv hx] using (c.continuousAt_symm hu).tendsto
  have hbase : ∀ᶠ u : ℝ × Rn n in 𝓝 u₀, c.symm u.2 ∈ e.baseSet :=
    (hc.comp (continuousAt_snd (p := u₀)).tendsto) (e.open_baseSet.mem_nhds he)
  have hsum : F =ᶠ[𝓝 u₀] fun u => (e (σ (g u))).2 + (e (pert (g u))).2 := by
    filter_upwards [hbase] with u hy
    exact map_add (e.continuousLinearEquivAt ℝ (c.symm u.2) hy)
      (s (c.symm u.2)) (P u.1 (c.symm u.2))
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Rn n)) (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) ∞ σ :=
    s.contMDiff_toFun.comp contMDiff_snd
  have hF : ∀ᶠ u in 𝓝 (ψ 0), ContDiffAt ℝ ∞ F u ∧ c.symm u.2 ∈ e.baseSet := by
    rw [hψ0]
    filter_upwards [hbase, hsum.eventuallyEq_nhds,
      (continuousAt_snd (p := u₀)).tendsto (c.open_target.mem_nhds hu)] with u hy heq hu'
    refine ⟨?_, hy⟩
    have h1 : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c.symm u.2 :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hu')
    have hg : ContMDiffAt 𝓘(ℝ, ℝ × Rn n) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Rn n)) ∞ g u :=
      (contDiffAt_fst.contMDiffAt).prod_mk (h1.comp u contDiffAt_snd.contMDiffAt)
    have hcomp (f : ℝ × B → TotalSpace (Rn r) E)
        (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Rn n)) (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) ∞ f)
        (hm : f (g u) ∈ e.source) :
        ContDiffAt ℝ ∞ (fun v => (e (f (g v))).2) u := by
      have h2 : ContMDiffAt (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r))
          (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) ∞ e (f (g u)) :=
        e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hm)
      exact ((h2.comp (f := f ∘ g) u ((hf _).comp (f := g) u hg)).snd).contDiffAt
    exact ((hcomp σ hs (e.mem_source.mpr hy)).add
      (hcomp pert hP (e.mem_source.mpr hy))).congr_of_eventuallyEq heq
  have hcomp := hψ.self_of_nhds.continuousAt.eventually hF
  have hz : ∀ᶠ p in 𝓝 (0 : Rn (d+1)), F (ψ p) = 0 := by
    filter_upwards [hchart, hcomp] with p hp he
    apply (hzero _ _ he.2).mpr
    change (s + P (γ p).1) (c.symm (c (γ p).2)) = 0
    rw [c.left_inv hp]
    exact (φ p).property.2
  let L := fun p => fderiv ℝ F (ψ p)
  have hA : ContinuousAt (fderiv ℝ ψ) 0 :=
    (hψ.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
  have hL : ContinuousAt L 0 :=
    (hF.self_of_nhds.1.fderiv_right (m := 0) (by simp)).continuousAt.comp
      hψ.self_of_nhds.continuousAt
  have hi : ∀ᶠ p in 𝓝 (0 : Rn (d+1)), Function.Injective (fderiv ℝ ψ p) :=
    hA.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem hinj)
  -- Preserve surjectivity by testing on a fixed right inverse at the origin.
  have hsur : Function.Surjective (L 0) := by
    change Function.Surjective (fderiv ℝ F (ψ 0))
    rw [hψ0]
    exact hsur₀
  obtain ⟨R, hR⟩ := (L 0).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsur)
  let T := R.toContinuousLinearMap
  have hcont : ContinuousAt (fun p => (L p).comp T) 0 :=
    ((ContinuousLinearMap.compL ℝ (Rn r) (ℝ × Rn n) (Rn r)).flip T).continuous.continuousAt.comp hL
  have hunit : IsUnit ((L 0).comp T) := by
    have he : (L 0).comp T = 1 := by
      ext1 z
      exact DFunLike.congr_fun hR z
    rw [he]
    exact isUnit_one
  have hu : ∀ᶠ p in 𝓝 (0 : Rn (d+1)), IsUnit ((L p).comp T) :=
    hcont.eventually (Units.isOpen.eventually_mem hunit)
  have hall : ∀ᶠ p in 𝓝 (0 : Rn (d+1)), p ∈ φ.source ∧ (γ p).2 ∈ c.source ∧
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
      rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self,
        finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrank
      rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ ψ p).toLinearMap) hI,
        finrank_euclideanSpace_fin]
      omega
  obtain ⟨V, hV, ho, hzero⟩ := mem_nhds_iff.mp hall
  exact ⟨V, ho, hzero, fun _ hp => (hV hp).1, fun _ hp => (hV hp).2, hA, hL⟩

end XT3PertGen
end


import VirtualFundamentalClass.Specs.VirtualFundamentalClass

open VFC
open Filter CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

theorem track_local_equation :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
  ∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (_hp : localized s p W.val) (_hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P → ∀ x : ↥(track s P), x.val.1 ∈ Set.Ioo (0 : ℝ) 1 →
    let c := chartAt (Rn n) x.val.2
    let u₀ := (x.val.1, c x.val.2)
    ∃ F : ℝ × Rn n → Rn r, F u₀ = 0 ∧ fderiv ℝ F u₀ = familyD s P x.val.1 x.val.2 ∧
      ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ F u ∧
        (F u = 0 ↔ (u.1, c.symm u.2) ∈ track s P) :=
by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE _ s d _ W p q _ _ c₀ c₁ _ _ P hP x ht c u₀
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
  refine ⟨F, ?_, rfl, ?_⟩
  · dsimp only [F, u₀]
    rw [c.left_inv hx]
    exact (hzero _ _ he).mpr x.property.2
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
  have hpert : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Rn n)) (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) ∞ pert :=
    hP.2.1
  filter_upwards [hbase, hsum.eventuallyEq_nhds,
    (continuousAt_snd (p := u₀)).tendsto (c.open_target.mem_nhds hu),
    (continuousAt_fst (p := u₀)).tendsto (isOpen_Ioo.mem_nhds ht)] with u hy heq hu' ht'
  constructor
  · have h1 : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c.symm u.2 :=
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
      (hcomp pert hpert (e.mem_source.mpr hy))).congr_of_eventuallyEq heq
  · exact (hzero u.1 _ hy).trans ⟨fun h => ⟨Set.Ioo_subset_Icc_self ht', h⟩, fun h => h.2⟩

end XT3PertGen
end

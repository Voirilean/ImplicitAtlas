import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPowChart

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff
open Metric

variable {M X Y : Type} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
  {p : M → X} {B : Set X} {d : ℕ}

theorem branches (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    {V : Set Y} {q : Y → X} (hr : radial V)
    (hq : ContinuousOn q V) (hm : MapsTo q V B) :
    ∃ u : Fin d → Y → M, (∀ i, ContinuousOn (u i) V) ∧
      (∀ i z, z ∈ V → p (u i z) = q z) ∧
      (∀ z ∈ V, Function.Injective (fun i => u i z)) ∧
      (∀ z ∈ V, ∀ y, p y = q z → ∃ i, u i z = y) := by
  classical
  let a := hr.choose
  let f : Y → B := fun z => if h : z ∈ V then ⟨q z,hm h⟩ else ⟨_,hm a.property⟩
  have he : ∀ z ∈ V, (f z).val = q z := fun z hz => by simp [f,hz]
  have hc : ContinuousOn f V :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hq.congr he)
  choose T hT using hT
  obtain ⟨v,hv,hvp,hvi,hvs⟩ := radial_lifts T hT hr hc
  refine ⟨fun i => Subtype.val ∘ v i,fun i => continuous_subtype_val.comp_continuousOn (hv i),
    fun i z hz => (congrArg Subtype.val (hvp i z hz)).trans (he z hz),
    fun z hz _ _ h => hvi z hz (Subtype.ext h),?_⟩
  intro z hz y hy
  have hy' : y ∈ p ⁻¹' B := show p y ∈ B by rw [hy];exact hm hz
  obtain ⟨i,hi⟩ := hvs z hz ⟨y,hy'⟩ (Subtype.ext (hy.trans (he z hz).symm))
  exact ⟨i,congrArg Subtype.val hi⟩

theorem regular_discs [T2Space M] [ChartedSpace ℂ M] [ChartedSpace ℂ X]
    {q : ℂ → X} {b : ℝ}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hb : 0 < b)
    (hq : ∀ z ∈ ball 0 b, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω q z)
    (hi : InjOn q (ball 0 b)) (hm : MapsTo q (ball 0 b) B) :
    ∃ c : Fin d → PartialHomeomorph ℂ M,
      (∀ i, (c i).source = ball 0 b) ∧
      (∀ i z, z ∈ (c i).source → p (c i z) = q z) ∧
      (∀ i z, z ∈ (c i).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i) z) ∧
      (∀ i z, z ∈ (c i).target → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i).symm z) ∧
      Pairwise (fun i j => Disjoint (c i).target (c j).target) ∧
      p ⁻¹' (q '' ball 0 b) = ⋃ i, (c i).target := by
  have hc : ContinuousOn q (ball 0 b) :=
    fun z hz => (hq z hz).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hp',hi',hs⟩ := branches hT (radial_convex (convex_ball _ _) ⟨_,mem_ball_self hb⟩) hc hm
  have hui : ∀ i, InjOn (u i) (ball 0 b) := by
    intro i z hz w hw he
    exact hi hz hw ((hp' i z hz).symm.trans ((congrArg p he).trans (hp' i w hw)))
  choose c hcs hcu hct hhol hinv using fun i =>
    pow_chart (e := 1) (q := q) hp hf isOpen_ball (hui i) (hu i)
      (by intro z hz;rw [pow_one];exact hq z hz) (by intro z hz;rw [pow_one];exact hp' i z hz)
  refine ⟨c,hcs,?_,hhol,hinv,?_,?_⟩
  · intro i z hz
    rw [hcu]
    exact hp' i z ((hcs i) ▸ hz)
  · intro i j hij
    rw [hct,hct]
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have hzw := hi hw hz ((hp' j w hw).symm.trans ((congrArg p he).trans (hp' i z hz)))
    subst w
    exact hij (hi' z hz he.symm)
  simp only [hct]
  apply Subset.antisymm
  · rintro y ⟨z,hz,hy⟩
    obtain ⟨i,hi⟩ := hs z hz y hy.symm
    exact mem_iUnion.mpr ⟨i,z,hz,hi⟩
  intro y hy
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
  exact ⟨z,hz,(hp' i z hz).symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

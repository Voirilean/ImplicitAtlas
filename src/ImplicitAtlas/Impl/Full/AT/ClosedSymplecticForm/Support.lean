import ImplicitAtlas.Impl.Full.AT.ClosedSymplecticForm.Basic

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.AT
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {f g : LocalTwoForm E M}

/-- Off-target values are not part of a chartwise two-form. -/
def ChartTargetAgree (f g : LocalTwoForm E M) : Prop :=
  ∀ p y, y ∈ (chartAt E p).target → f p y = g p y

theorem ChartTargetAgree.symm (h : ChartTargetAgree E f g) : ChartTargetAgree E g f :=
  fun p y hy => (h p y hy).symm

theorem ChartTargetAgree.germ (h : ChartTargetAgree E f g) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) (u v : E) :
    (fun z => f p z u v) =ᶠ[𝓝 y] (fun z => g p z u v) := by
  filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
  rw [h p z hz]

/-- Agreement on the open target gives agreement of every derivative
used to test closedness, as well as smoothness and overlap glue. -/
theorem symplecticInCharts_of_agree (h : ChartTargetAgree E f g)
    (hf : symplecticInCharts E f) : symplecticInCharts E g := by
  refine ⟨?_,?_⟩
  · intro p y hy
    have hp := hf.1 p y hy
    refine ⟨?_,?_,?_⟩
    · rw [← h p y hy]
      exact hp.1
    · intro u v
      exact (hp.2.1 u v).congr_of_eventuallyEq (h.germ E p y hy u v).symm
    · intro u v w
      have h1 := (h.germ E p y hy v w).fderiv_eq (𝕜 := ℝ)
      have h2 := (h.germ E p y hy w u).fderiv_eq (𝕜 := ℝ)
      have h3 := (h.germ E p y hy u v).fderiv_eq (𝕜 := ℝ)
      rw [← h1,← h2,← h3]
      exact hp.2.2 u v w
  · intro p q x hxp hxq u v
    have hy := (chartAt E p).map_source hxp
    have hz := (chartAt E q).map_source hxq
    dsimp only
    rw [← h p (chartAt E p x) hy,← h q (chartAt E q x) hz]
    exact hf.2 p q x hxp hxq u v

theorem symplecticInCharts_agree_iff (h : ChartTargetAgree E f g) :
    symplecticInCharts E f ↔ symplecticInCharts E g :=
  ⟨symplecticInCharts_of_agree E h, symplecticInCharts_of_agree E (h.symm E)⟩

/-- The corrected conversion is independent of unrestricted extension
values, including the equality at the centre of each chart. -/
theorem localToGW_agree_iff (h : ChartTargetAgree E f g) :
    LocalToGW E M f ↔ LocalToGW E M g := by
  constructor
  · intro H hm hg
    obtain ⟨σ,hcenter,hchart⟩ := H hm ((symplecticInCharts_agree_iff E h).mpr hg)
    refine ⟨σ,?_,?_⟩
    · intro x v w
      rw [← h x _ ((chartAt E x).map_source (mem_chart_source E x))]
      exact hcenter x v w
    · intro x y hy u v
      rw [← h x y hy]
      exact hchart x y hy u v
  · intro H hm hf
    obtain ⟨σ,hcenter,hchart⟩ := H hm ((symplecticInCharts_agree_iff E h).mp hf)
    refine ⟨σ,?_,?_⟩
    · intro x v w
      rw [h x _ ((chartAt E x).map_source (mem_chart_source E x))]
      exact hcenter x v w
    · intro x y hy u v
      rw [h x y hy]
      exact hchart x y hy u v

theorem chartwiseOfGW_agree_iff (σ : AN.SymplecticStructure 𝓘(ℝ, E) M)
    (h : ChartTargetAgree E f g) : ChartwiseOfGW E M σ f ↔ ChartwiseOfGW E M σ g := by
  constructor
  · rintro ⟨he,hs⟩
    refine ⟨?_, (symplecticInCharts_agree_iff E h).mp hs⟩
    intro x y hy u v
    rw [← h x y hy]
    exact he x y hy u v
  · rintro ⟨he,hs⟩
    refine ⟨?_, (symplecticInCharts_agree_iff E h).mpr hs⟩
    intro x y hy u v
    rw [h x y hy]
    exact he x y hy u v

theorem chartwiseToClosedSymplectic_agree_iff (h : ChartTargetAgree E f g) :
    chartwiseToClosedSymplectic E M f ↔ chartwiseToClosedSymplectic E M g := by
  constructor
  · intro H hg
    obtain ⟨K,hK⟩ := H ⟨hg.1,(symplecticInCharts_agree_iff E h).mpr hg.2⟩
    refine ⟨K,?_⟩
    intro x y hy u v
    rw [← h x y hy]
    exact hK x y hy u v
  · intro H hf
    obtain ⟨K,hK⟩ := H ⟨hf.1,(symplecticInCharts_agree_iff E h).mp hf.2⟩
    refine ⟨K,?_⟩
    intro x y hy u v
    rw [h x y hy]
    exact hK x y hy u v

/-- Alter precisely one off-target coefficient. No smoothness or
closedness assumption is made at the altered point. -/
def offTargetPatch (f : LocalTwoForm E M) (p : M) (y : E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : LocalTwoForm E M :=
  fun q z => if q = p ∧ z = y then B else f q z

theorem offTargetPatch_agree (f : LocalTwoForm E M) (p : M) (y : E)
    (hy : y ∉ (chartAt E p).target) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    ChartTargetAgree E f (offTargetPatch E f p y B) := by
  intro q z hz
  have hne : ¬ (q = p ∧ z = y) := by
    rintro ⟨rfl,rfl⟩
    exact hy hz
  simp [offTargetPatch,hne]

/-- Pullback of a skew form is alternating even at an arbitrary
ambient argument of the total Lean function chartTwoForm. -/
theorem chartTwoForm_diagonal (σ : AN.SymplecticStructure 𝓘(ℝ, E) M)
    (p : M) (y v : E) : AN.chartTwoForm 𝓘(ℝ, E) M σ.omega p y v v = 0 := by
  unfold AN.chartTwoForm
  let w := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
    (extChartAt 𝓘(ℝ, E) p).target y v
  change σ.omega _ w w = 0
  have h := σ.skew _ w w
  linarith

/-- Regression of the previous overstrong all-ambient-y conversion.
Given a chart with a proper target and an original chartwise
symplectic form, an arbitrary nonalternating coefficient at the
off-target point gives another valid raw form which cannot have
the old all-y comparison with any actual GW/AN symplectic form.
This is a general obstruction, not a fully instantiated closed
manifold counterexample. -/
theorem offTargetPatch_rejects_old_conversion (f : LocalTwoForm E M)
    (hf : symplecticInCharts E f) (p : M) (y : E) (hy : y ∉ (chartAt E p).target)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : E) (hv : B v v ≠ 0) :
    symplecticInCharts E (offTargetPatch E f p y B) ∧
    ¬ ∃ σ : AN.SymplecticStructure 𝓘(ℝ, E) M,
       ∀ x z u w, AN.chartTwoForm 𝓘(ℝ, E) M σ.omega x z u w = offTargetPatch E f p y B x z u w := by
  refine ⟨symplecticInCharts_of_agree E (offTargetPatch_agree E f p y hy B) hf,?_⟩
  rintro ⟨σ,hσ⟩
  apply hv
  have hh := hσ p y v v
  rw [chartTwoForm_diagonal E σ p y v] at hh
  simpa [offTargetPatch] using hh.symm

end ImplicitAtlas.Full.AT
end

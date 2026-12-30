import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCylinder

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X F : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  [TopologicalSpace F] [DiscreteTopology F] [Finite F]

/-- The inverse image of an embedded annulus in a finite covering splits
into power maps. The inner radius can be zero (a punctured disc). -/
theorem annular_cover (T : X → Trivialization F p) (hT : ∀ x, x ∈ (T x).baseSet)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) {f : ℂ → X}
    (hf : ContinuousOn f (ringDomain a b)) (hi : InjOn f (ringDomain a b)) :
    ∃ (P : Equiv.Perm F) (t : Finset F) (u : F → ℂ → E),
      (∀ i, ContinuousOn (u i) (rootDomain (degreeAt P i) (ringDomain a b))) ∧
      (∀ i, InjOn (u i) (rootDomain (degreeAt P i) (ringDomain a b))) ∧
      (∀ i z, z ∈ rootDomain (degreeAt P i) (ringDomain a b) →
        p (u i z) = f (z ^ degreeAt P i)) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint
        (u i '' rootDomain (degreeAt P i) (ringDomain a b))
        (u j '' rootDomain (degreeAt P j) (ringDomain a b))) ∧
      p ⁻¹' (f '' ringDomain a b) =
        ⋃ i ∈ t, u i '' rootDomain (degreeAt P i) (ringDomain a b) := by
  classical
  let A := ringDomain a b
  let U := Complex.exp ⁻¹' A
  have hc : IsConnected U := ⟨ring_log_nonempty ha hb,(ring_log_convex a b).isPreconnected⟩
  have hcov : IsCoveringMap p := IsCoveringMap.mk _ (fun _ => F) T hT
  obtain ⟨s,hs,hp,hj,he⟩ := radial_lifts T hT
    (radial_convex (ring_log_convex a b) hc.nonempty)
    (hf.comp Complex.continuous_exp.continuousOn (fun _ h => h))
  obtain ⟨P,hP⟩ := turn_perm (f := f) hcov hc hs hp hj he
  have ht := turn_iterate P hP
  have hh := fun i z hz w hw => lift_same_sheet (f := f) P ht hp hj hi i (z := z) (w := w) hz hw
  let u := fun i => s i ∘ rootLog (degreeAt P i)
  have hu : ∀ i, u i '' rootDomain (degreeAt P i) A = s i '' U :=
    fun i => descent_image (degreeAt_pos P i) (s i) (hh i)
  obtain ⟨t,hit,hts⟩ := representatives (fun i => s i '' U)
  refine ⟨P,t,u,fun i => descent_cont (ringDomain_open a b) (degreeAt_pos P i) (s i) (hs i)
    (hh i),fun i => descent_injective (degreeAt_pos P i) (s i) (hh i),?_,?_,?_⟩
  · intro i z hz
    exact (hp i _ (rootLog_mem hz)).trans (congrArg f (exp_rootLog hz.1))
  · intro i hi' j hj' hne
    rw [hu,hu]
    exact turn_disjoint (f := f) P ht hp hj hi i j fun h => hne (hit hi' hj' h)
  apply Subset.antisymm
  · rintro y ⟨z,hz,hzy⟩
    have hlog : Complex.exp (Complex.log z) = z := Complex.exp_log (ringDomain_nonzero ha hz)
    have hm : Complex.log z ∈ U := by change Complex.exp _ ∈ A;rw [hlog];exact hz
    obtain ⟨i,hi'⟩ := he _ hm y (by rw [Function.comp_apply,hlog,hzy])
    obtain ⟨j,hjt,hji⟩ := hts i
    refine mem_iUnion₂.mpr ⟨j,hjt,?_⟩
    rw [hu,hji]
    exact ⟨_,hm,hi'⟩
  intro y hy
  obtain ⟨i,_,hy⟩ := mem_iUnion₂.mp hy
  rw [hu] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨_,hz,(hp i z hz).symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts

/-!
# Existence of the coordinate cover used by the vertical analysis

`Vertical.Cover a` asks for finitely many discs on the normalization, with compact cores which
cover it, on each of which the map lands in one chart of the target.  The discs built here are
holomorphic coordinates `chartAt ℂ z` followed by the standard isometry `ℂ ≃ ℝ²`, the cores are
round discs, and a strictly bigger closed disc still satisfies the target condition.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {ι : Type} [Fintype ι]
  {α : ι → ThickeningDatum g n atlas J}

/-- Every thickened map admits a cover by round discs in holomorphic coordinates, with room to
spare around each core. -/
theorem exists_cover (a : ThickenedMap J β α) :
    ∃ H : Vertical.Cover a,
      (∀ i, ∃ z : a.domain.curve.N,
        (H.coord i).source ⊆ (chartAt ℂ z).source ∧
        Set.EqOn (H.coord i) (fun x => Complex.orthonormalBasisOneI.repr (chartAt ℂ z x))
          (H.coord i).source ∧
        H.center i = a.u (a.domain.curve.ν z)) ∧
      ∀ i, ∃ (c : EL.PlaneCoord) (r R : ℝ), 0 < r ∧ r < R ∧ H.core i = Metric.ball c r ∧
        Metric.closedBall c R ⊆ (H.coord i).target ∧
        ∀ y ∈ Metric.closedBall c R,
          a.u (a.domain.curve.ν ((H.coord i).symm y)) ∈ (chartAt V (H.center i)).source := by
  classical
  haveI : FiniteDimensional ℝ V := W.symp.finite
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) := a.smooth
  let L : ℂ ≃L[ℝ] EL.PlaneCoord := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let S : a.domain.curve.N → Set a.domain.curve.N := fun z =>
    (a.u ∘ a.domain.curve.ν) ⁻¹' (chartAt V (a.u (a.domain.curve.ν z))).source
  have hS : ∀ z, IsOpen (S z) := fun z => (chartAt V _).open_source.preimage hu.continuous
  let e : a.domain.curve.N → PartialHomeomorph a.domain.curve.N EL.PlaneCoord := fun z =>
    ((chartAt ℂ z).transHomeomorph L.toHomeomorph).restrOpen (S z) (hS z)
  have hz : ∀ z, z ∈ (e z).source := fun z => ⟨mem_chart_source ℂ z, mem_chart_source V _⟩
  have hR : ∀ z, ∃ R : ℝ, 0 < R ∧ Metric.closedBall (e z z) R ⊆ (e z).target := by
    intro z
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (e z).open_target _ ((e z).map_source (hz z))
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans h⟩
  choose R hR0 hRt using hR
  have hfit : ∀ z, ∀ y ∈ Metric.closedBall (e z z) (R z),
      a.u (a.domain.curve.ν ((e z).symm y)) ∈
        (chartAt V (a.u (a.domain.curve.ν z))).source :=
    fun z y hy => ((e z).map_target (hRt z hy)).2
  have hsub : ∀ z, closure (Metric.ball (e z z) (R z / 2)) ⊆ Metric.closedBall (e z z) (R z) :=
    fun z => Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (half_le_self (hR0 z).le))
  let O : a.domain.curve.N → Set a.domain.curve.N := fun z =>
    (e z).source ∩ e z ⁻¹' Metric.ball (e z z) (R z / 2)
  have hO : ∀ z, IsOpen (O z) := fun z => (e z).isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    (fun z _ => Set.mem_iUnion.2 ⟨z, hz z, Metric.mem_ball_self (half_pos (hR0 z))⟩)
  let f : Fin t.card → a.domain.curve.N := fun i => (t.equivFin.symm i).1
  refine ⟨{
    count := t.card
    dim := Module.finrank ℝ V
    frame := ContinuousLinearEquiv.ofFinrankEq (by simp)
    coord := fun i => e (f i)
    smooth := fun i => ?_
    inv := fun i => ?_
    core := fun i => Metric.ball (e (f i) (f i)) (R (f i) / 2)
    isOpen := fun i => Metric.isOpen_ball
    compact := fun i => And.intro
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hsub (f i)))
      ((hsub (f i)).trans (hRt (f i)))
    covers := fun z => ?_
    center := fun i => a.u (a.domain.curve.ν (f i))
    fits := fun i y hy => hfit (f i) y (hsub (f i) hy) }, fun i => ?_, fun i => ?_⟩
  · exact (L : ℂ →L[ℝ] EL.PlaneCoord).contMDiff.comp_contMDiffOn
      (contMDiffOn_chart.mono Set.inter_subset_left)
  · exact contMDiffOn_chart_symm.comp
      (L.symm : EL.PlaneCoord →L[ℝ] ℂ).contMDiff.contMDiffOn fun y hy => hy.1
  · obtain ⟨w, hw, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
    refine ⟨t.equivFin ⟨w, hw⟩, ?_⟩
    have hf : f (t.equivFin ⟨w, hw⟩) = w := by simp [f]
    have h' : z ∈ O (f (t.equivFin ⟨w, hw⟩)) := by rw [hf]; exact h
    exact h'
  · exact ⟨f i, Set.inter_subset_left, fun x _ => rfl, rfl⟩
  · exact ⟨e (f i) (f i), R (f i) / 2, R (f i), half_pos (hR0 _), half_lt_self (hR0 _), rfl,
      hRt _, hfit _⟩

end ImplicitAtlas.Full.GW.Vertical

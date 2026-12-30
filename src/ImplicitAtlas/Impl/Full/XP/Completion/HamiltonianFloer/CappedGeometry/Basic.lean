import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit
import ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.Basic

/-!
# Flat reduction for `XT3_HF_CAPPED_GEOMETRY`

Assembles `ImplicitAtlas.Full.HF.HamiltonianFloerSplit.CappedGeometryStep` from the six flat
child obligations of `CappedGeometrySplit`, together with two direct local reductions:
1. Existence and uniqueness of `ChernPeriod D M c` from `ContinuationAll` (providing a tame
   almost complex structure `J : GW.TameJ M`) and `GW.FirstChernPairing.Basic.proved`.
2. `CellsGiveSimplices M n` from `FlowStatement M` and the smoothness/constancy/regularity
   fields of `JHCell M n`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.CappedGeometrySplit

private theorem nonempty_tameJ_of_continuation
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) (hcont : Ordinary.Continuation M) :
    Nonempty (GW.TameJ M) := by
  obtain ⟨S, ⟨hcell, _⟩, ⟨⟨s0⟩, _⟩⟩ := hcont.2.2.1.2.1
  let j0 : JCell M 0 := cast (hcell 0) s0
  exact ⟨j0.val (vertexPt (0 : Fin 1))⟩

private theorem chernPeriod_existsUnique
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) (hcont : Ordinary.Continuation M)
    (D : DiskChain) (x : X) :
    ∃! c : sphereGroup D x →+ ℤ, ChernPeriod D M c := by
  obtain ⟨J⟩ := nonempty_tameJ_of_continuation M hcont
  have hfc : GW.FirstChernStatement M :=
    ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic.proved M
  obtain ⟨φ, hφ, _⟩ := hfc.1 J
  refine ⟨φ.toAddMonoidHom.comp (sphereGroup D x).subtype, ⟨J, φ, hφ, fun _ => rfl⟩, ?_⟩
  rintro c' ⟨J', φ', hφ', hc'⟩
  have hEq : φ' = φ := hfc.2 J' J φ' φ hφ' hφ
  ext a
  exact (hc' a).trans (congrArg (fun f : GW.H₂ X →ₗ[ℤ] ℤ => f a.val) hEq)

private theorem cellsGiveSimplices_of_flow
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) (hflow : FlowStatement M) (n : ℕ) :
    CellsGiveSimplices M n := by
  intro σ
  let J := σ.1
  let H := σ.2
  have hconst : ∀ i : Fin (n + 1),
      ∀ᶠ p in 𝓝 (AN.FloerSimplex.vertex i),
        (H.val p.val).value = (H.val (AN.FloerSimplex.vertex i).val).value ∧
        (J.val p.val).ac = (J.val (AN.FloerSimplex.vertex i).val).ac := by
    intro i
    obtain ⟨εH, hεH, hH⟩ := H.property.2.1 i
    obtain ⟨εJ, hεJ, hJ⟩ := J.property.2.1 i
    let ε : ℝ := min εH εJ
    have hε : 0 < ε := lt_min hεH hεJ
    let U : Set (AN.FloerSimplex n) :=
      Subtype.val ⁻¹' Metric.ball (vertexPt i) ε
    have hUopen : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
    have hUmem : AN.FloerSimplex.vertex i ∈ U := by
      show dist (AN.FloerSimplex.vertex i).val (vertexPt i) < ε
      change dist (vertexPt i) (vertexPt i) < ε
      rw [dist_self]
      exact hε
    refine Filter.mem_of_superset (hUopen.mem_nhds hUmem) ?_
    intro p hp
    have hdist : ‖p.val - vertexPt i‖ < ε := by
      simpa [dist_eq_norm] using hp
    have h0H : ‖vertexPt i - vertexPt i‖ < εH := by
      simpa [sub_self, norm_zero] using hεH
    have h0J : ‖vertexPt i - vertexPt i‖ < εJ := by
      simpa [sub_self, norm_zero] using hεJ
    have hvmem : vertexPt i ∈ AN.floerSimplex n := (AN.FloerSimplex.vertex i).property
    have hHeq : H.val p.val = H.val (vertexPt i) :=
      hH p.val p.property (vertexPt i) hvmem (lt_of_lt_of_le hdist (min_le_left _ _)) h0H
    have hJeq : J.val p.val = J.val (vertexPt i) :=
      hJ p.val p.property (vertexPt i) hvmem (lt_of_lt_of_le hdist (min_le_right _ _)) h0J
    exact ⟨congrArg Hamiltonian.value hHeq, congrArg GW.TameJ.ac hJeq⟩
  refine ⟨{
    hamiltonian := fun p => (H.val p.val).value
    almostComplex := fun p => (J.val p.val).ac
    hamiltonian_smooth :=
      ⟨fun q => (H.val q.1).value q.2.1 (q.2.2 : AN.FloerTime),
        H.property.1.contMDiffOn, fun _ _ _ => rfl⟩
    complex_smooth :=
      letI := M.symp.manifold
      ⟨fun q => (⟨q.2.1, (J.val q.1).ac.endo q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X),
        J.property.1.contMDiffOn, fun _ _ _ => rfl⟩
    tame := fun p => (J.val p.val).tame
    constantNear := hconst
    compatible := fun i => J.property.2.2 i
    flow := fun i =>
      let F := Classical.choice (hflow (H.val (vertexPt i))).1
      toVertexFlow F (H.property.2.2 i F)
  }, fun _ => rfl, fun _ => rfl⟩

theorem proved : CappedGeometryStep := by
  intro hcont E _ _ _ X _ _ M
  have hst : SphereTriangleAll := ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.Basic.proved
  have hfl : FlowAll := ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Basic.proved
  have hcv : CoverAll := ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.Basic.proved hcont hst
  have haa : AreaActionAll := ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.Basic.proved hcont hst
  have hczl : CZLinearAll := ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.Basic.proved
  have hczg : CZGeomAll := ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.Basic.proved hcont hst hfl hczl
  have hSphere : SphereImageStatement X := (hst X).1
  have hTri : TriangleStatement X := (hst X).2
  have hFlow : FlowStatement M := hfl E X M
  have hCover : CoverStatement M := hcv E X M
  have hAreaAction : AreaActionOn M := haa E X M
  have hCZGeom : CZGeomOn M := hczg E X M
  have hPeriod : PeriodStatement M := by
    intro D x
    refine ⟨chernPeriod_existsUnique M (hcont E X M) D x, (hAreaAction D x).1, ?_⟩
    intro H F hreg p
    exact ⟨(hCZGeom D x).1 H F hreg p, (hAreaAction D x).2.1 H F hreg p⟩
  have hRecap : RecappingStatement M := by
    intro D x c r hc hr H F hreg a p q hpq i j s t hi hj hs ht
    refine Prod.ext ?_ ?_
    · exact (hCZGeom D x).2 c hc H F hreg a p q hpq i j hi hj
    · exact (hAreaAction D x).2.2 r hr H F hreg a p q hpq s t hs ht
  exact ⟨hSphere, hFlow, hCover, hPeriod, hRecap, hTri, cellsGiveSimplices_of_flow M hFlow⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry
end

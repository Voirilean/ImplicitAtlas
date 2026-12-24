import ImplicitAtlas.Specs.Full.HF.OrdinaryFloerGeometry
noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
namespace Ordinary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
open scoped TensorProduct


variable {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
variable {B : Parameter M} {D : B.Diagram}



attribute [local instance] Package.norm Package.real Package.fd

/-- The cover on the actual atlas produces a stable solution of the thickened
equation in the specified closed stratum, regular for the same derivative. -/
theorem Charts.regularRepresentative {R : Realization B D} {A : FA.EquivariantCornerAtlas D}
    {t : FA.FlowTriple B.P} {s : D.X.Strata t} (C : Charts U R A t s)
    (x : FA.CornerSpace D.toFlowCategoryDiagram t s) :
    ∃ (I : Finset (Labels A t s)) (y : (A.atlas t s).atlas.charts.space I)
      (b : StableThickened (I.map C.label)),
      GA.Foot (A.atlas t s).atlas.transitions ∅ I y ((A.atlas t s).atlas.base x) ∧
      Quot.mk _ b = (C.chart I y).val ∧
      Quot.mk _ b ∈ StratumSet (I.map C.label) (R.stratum t s) ∧
      b.1.2.IsRegular ((C.pkg I).data.linearization b.1) ∧
      0 ≤ (C.pkg I).data.dimension (B.P.grade _ t.p) (B.P.grade _ t.q) s.codim := by
  obtain ⟨I,y,hy,hf⟩ := C.cover x
  obtain ⟨b,hb,hr⟩ := (C.regular I y).mp hy
  exact ⟨I,y,b,hf,hb,hb.symm ▸ (C.chart I y).property,hr,C.dimension I y hy⟩

end Ordinary
end ImplicitAtlas.Full.HF
end

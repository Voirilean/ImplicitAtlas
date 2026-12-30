import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointStable
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Family

/-! Retain the Schiffer parameters on the original normalization and adjoin
a sphere carrying no deformation point. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

variable {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
variable {m : ℕ} (S : Setup N m)

theorem left_val (x y : N) :
    chartAt ℂ (Sum.inl x : N ⊕ RiemannSphere) (Sum.inl y) = chartAt ℂ x y := by
  rw [show chartAt ℂ (Sum.inl x : N ⊕ RiemannSphere) =
    (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inl from rfl,
    PartialHomeomorph.lift_openEmbedding_apply]

theorem right_val (x y : RiemannSphere) :
    chartAt ℂ (Sum.inr x : N ⊕ RiemannSphere) (Sum.inr y) = chartAt ℂ x y := by
  rw [show chartAt ℂ (Sum.inr x : N ⊕ RiemannSphere) =
    (chartAt ℂ x).lift_openEmbedding Topology.IsOpenEmbedding.inr from rfl,
    PartialHomeomorph.lift_openEmbedding_apply]

def plus : Setup (N ⊕ RiemannSphere) m where
  p i := Sum.inl (S.p i)
  ρ := S.ρ
  pos := S.pos
  sub i := by
    rw [left_val]
    exact S.sub i
  disj i j hij := by
    rw [left_val,left_val]
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    have he : (chartAt ℂ (S.p j)).symm v = (chartAt ℂ (S.p i)).symm u := Sum.inl.inj e
    exact disjoint_left.mp (S.disj i j hij) ⟨u,hu,rfl⟩ ⟨v,hv,he⟩

theorem plus_K (i : Fin m) :
    (plus S).K i = Sum.inl '' S.K i := by
  unfold K
  change (chartAt ℂ (Sum.inl (S.p i) : N ⊕ RiemannSphere)).symm ''
    Metric.closedBall (chartAt ℂ (Sum.inl (S.p i) : N ⊕ RiemannSphere)
      (Sum.inl (S.p i))) (S.ρ / 2) = _
  rw [left_val,Set.image_image]
  rfl

theorem plus_old (x : N) : Sum.inl x ∈ (plus S).O ↔ x ∈ S.O := by
  simp only [O,mem_compl_iff,mem_iUnion,plus_K,mem_image,Sum.inl.injEq,exists_eq_right]

theorem plus_new (s : RiemannSphere) : Sum.inr s ∈ (plus S).O := by
  simp [O,plus_K]

variable [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℂ,ℂ) ω N]

theorem left_nodeChart (x : N) (z : ℂ) :
    (nodeChart (plus S) (Sum.inl x)).symm z = Sum.inl ((nodeChart S x).symm z) := by
  rw [nodeChart_symm,nodeChart_symm,left_val]
  rfl

theorem right_nodeChart (x : RiemannSphere) (z : ℂ) :
    (nodeChart (plus S) (Sum.inr x)).symm z =
      Sum.inr ((chartAt ℂ x).symm (z + chartAt ℂ x x)) := by
  rw [nodeChart_symm,right_val]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge


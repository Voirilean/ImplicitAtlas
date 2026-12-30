import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPinSetup

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n m d G l : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (g : LiftedSite C D → PartialHomeomorph ℂ A.val.curve.N)
    (β : Fin R.δ ≃ NodeIndex C D) (α : Fin R.m ≃ Shift C d ⊕ Fin l)

/-- Position of a capped covering in the auxiliary marked plumbing model.
Only chart coordinates and indices are prescribed. -/
def fitted (φ : Fin n → MarkIndex C D) : Prop :=
  R.S.ρ = C.ρ ∧ R.ρ < C.ρ / 2 ∧
  (∀ k, (g k).source = cap (exponent C D k) (limitRadius C k.1)) ∧
  (∀ k, chartAt ℂ (g k 0) = (g k).symm) ∧
  Pairwise (fun j k => Disjoint (g j).target (g k).target) ∧
  (∀ j v, R.br (j,v) = g (nodeIndex C D (β j) v) 0) ∧
  (∀ j, R.S.p (α.symm (.inl j)) = g (schifferIndex C D j) 0) ∧
  (∀ j, R.q (finSumFinEquiv (.inl j : Fin n ⊕ Fin m)) = g (markIndex C D (φ j)) 0)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

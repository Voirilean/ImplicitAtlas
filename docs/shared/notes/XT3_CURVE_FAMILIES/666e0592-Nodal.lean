import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.GlueCorrected
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PairedAnalytic

/-! Local classification for arbitrary nodal source, target and central marked isomorphism. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
open Buffer Interpolation Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

set_option maxHeartbeats 1800000 in
theorem nodal (g n : ℕ) (hg : stableRange g n)
    (F : CurveFamilyData g n) (b : F.B) (hne : (F.obj b).val.curve.nodes.Nonempty)
    (hks : KSInjective F b) (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val) : Nonempty (LocalClassification F Q b c e) := by
  obtain ⟨D,N,O,X,Y,τ,hN,hcN,hO,_,hX,hY,hτ,_,_,_,_,_,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,_,hi,V,W,φ,ψ,hV,hcV,hW,hψ,hmarks,a,U,A,B,h⟩ :=
    paired_analytic hg F b hne hks Q c e
  exact glue_corrected D Q c e hg hne h (V := V) (W := W) (O := O) (N := N)
    ⟨hV,hcV,hW⟩ hψ ⟨hmatch,hcoord⟩ hN hcN hi hτ
    (fun j => ⟨hO j,hX j,hY j,hprod j,hinj j,hns j⟩) hmarks hdisj hsurj

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink

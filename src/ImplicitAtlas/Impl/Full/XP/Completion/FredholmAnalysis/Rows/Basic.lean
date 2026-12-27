import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Comparison.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Basic

/-!
# Assembly of the cylindrical end Fredholm theory, the weighted inclusion, the linearized
perturbation and the comparison of the two rows

The four statements are assembled from the results on the realizations and Fredholm property of
the cylindrical rows, the pullback estimate and the weighted inclusion, the order zero part,
the lifting after removing the node, the point evaluations and the row comparison
(Pardon, arXiv:1309.2370v6, §B.5, §C.4, §C.5, §C.11).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm

/-- The cylindrical rows are realized by bounded Fredholm operators (Lockhart–McOwen). -/
theorem cylindrical : CylindricalEllipticAnalysis := by
  intro ι _ _ D k δb δm hD
  obtain ⟨X⟩ := boundedRealization ι D k δb δm hD
  have hr := isClosed_range_and_finiteDimensional_ker ι D k δb δm hD X
  have hc := finiteDimensional_coker ι D k δb δm hD X
  refine ⟨{
    Xs := X.Xs, Xt := X.Xt, normedS := X.normedS, spaceS := X.spaceS, completeS := X.completeS,
    normedT := X.normedT, spaceT := X.spaceT, completeT := X.completeT, relS := X.relS,
    relT := X.relT, isRealizationS := X.isRealizationS, isRealizationT := X.isRealizationT,
    op := X.op, realizes := X.realizes, fredholm := ⟨hr.1, hr.2, hc⟩ }⟩

/-- The order zero part is compact and the lifting after removing the node holds. -/
theorem linearizedPerturbation : LinearizedPerturbationAnalysis := by
  intro ι _ _ L k δb δm hD hdec R
  exact ⟨ZeroOrder.proved ι L k δb δm hD hdec R, Lifting.proved ι L k δb δm hD hdec R⟩

theorem proved :
    CylindricalEllipticAnalysis ∧ WeightedInclusionStatement ∧ LinearizedPerturbationAnalysis ∧
      EllipticFredholmComparison := by
  refine ⟨cylindrical, Inclusion.proved Pullback.proved, linearizedPerturbation, ?_⟩
  intro ι _ _ L k δb δm hD hdec R
  exact ⟨Evaluations.proved ι L k δb δm hD hdec R,
    Comparison.proved linearizedPerturbation ι L k δb δm hD hdec R⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows

import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.Basic

/-!
# The order zero parts of the two rows are compact

Assembly of the three statements on the order zero part: a bounded order zero part exists on
both rows, its component on the ordinary row is compact, and its component on the weighted row
is compact (Pardon, arXiv:1309.2370v6, §B.5, §C.5).
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder

open ImplicitAtlas.Full.EL

theorem proved :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → L.endDecay →
      ∀ R : ComparisonRealization L.data k δb δm,
        ∃ Z : ZeroOrderPart L k δb δm R, CompactZeroOrder L k δb δm R Z := by
  intro ι _ _ L k δb δm hD hdec R
  obtain ⟨Z⟩ := Bound.proved ι L k δb δm hD hdec R
  exact ⟨Z, Ordinary.proved ι L k δb δm hD hdec R Z, Weighted.proved ι L k δb δm hD hdec R Z⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder

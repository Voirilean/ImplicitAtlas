import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Fibres

/-!
Convexity of the good index sets at a point (Pardon, arXiv:1309.2370v6, 3.1.1 and 4.1.2):
if `I ⊆ J ⊆ K` and the charts `I` and `K` have regular points over `x`, so does `J`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodConvex

theorem good_convex {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : ImplicitAtlas.Full.GA.Atlas X ι d) {x : X} {I J K : Finset ι}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) (hI : Good A x I) (hK : Good A x K) : Good A x J := by
  obtain ⟨z, -, hz⟩ := exists_pair A hI hK (hIJ.trans hJK)
  obtain ⟨z₀, -, hz₂⟩ := (A.compatible.2.1 I J K hIJ hJK z.val (pt A hI).val).1 hz
  have hreg : z₀ ∈ A.charts.reg J :=
    (A.lifts I J hIJ z₀ (pt A hI).val hz₂ (pt A hI).property).1
  exact ⟨⟨z₀, hreg⟩, over_of_foot A hIJ hz₂ (pt_over A hI)⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodConvex

end

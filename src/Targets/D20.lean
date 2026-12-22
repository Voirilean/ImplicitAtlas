import ImplicitAtlas.Specs.PartialPush

open CategoryTheory
noncomputable section
namespace ImplicitAtlas


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)
  {I J I' J' I'' J'' : Finset ι}


theorem verify_d20_obstruction (p : ↥(deformation A I J)) :
    deformationObs A I J p = p.val.1 := rfl

theorem verify_d20_push (I J : Finset ι) :
    partialPush A I J =
      (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).map
        (relativeMap (deformationSupport A I J ⟨Set.univ, isCompact_univ⟩)ᶜ
          {w | w ≠ 0} (deformationObs A I J) (deformationObs_pair A I J)) := rfl

theorem verify_d20_partialTransition_push (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) :
    partialTransition A h g k ⟨Set.univ, isCompact_univ⟩ ≫ partialPush A I' J' =
      partialPush A I J := partialTransition_push A h g k


end ImplicitAtlas
end

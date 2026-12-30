import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSwitchAt
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRegularMatch

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


variable {M M' N X J : Type} {d : ℕ} {u : J → Fin d → N → M} {u' : J → Fin d → N → M'}
  {p : M → X} {f : N → X} {V : J → Set N}

theorem choose_map [Nonempty M'] {U : Set N}
    (hs : ∀ j, V j ⊆ U) (hi : InjOn f U)
    (he : ∀ j i y, y ∈ V j → p (u j i y) = f y)
    (ht : ∀ j k i l y, y ∈ V j ∩ V k → u j i y = u k l y → u' j i y = u' k l y) :
    ∃ g : M → M', ∀ j i y, y ∈ V j → g (u j i y) = u' j i y := by
  classical
  have h : ∀ x, ∃ z : M', ∀ j i y, y ∈ V j → u j i y = x → z = u' j i y := by
    intro x
    by_cases hx : ∃ j i y, y ∈ V j ∧ u j i y = x
    · obtain ⟨j,i,y,hy,rfl⟩ := hx
      refine ⟨u' j i y,?_⟩
      intro k l w hw h
      have heq := hi (hs k hw) (hs j hy)
        ((he k l w hw).symm.trans ((congrArg p h).trans (he j i y hy)))
      subst w
      exact ht j k i l y ⟨hy,hw⟩ h.symm
    exact ⟨Classical.arbitrary _,fun j i y hy h => False.elim (hx ⟨j,i,y,hy,h⟩)⟩
  choose g hg using h
  exact ⟨g,fun j i y hy => hg _ j i y hy rfl⟩

theorem patch_injective {U : Set N} {e : J → Set N}
    (hi : InjOn f U) (he : ∀ j i y, y ∈ e j → p (u j i y) = f y)
    (hg : ∀ j, e j ⊆ U) (j : J) (i : Fin d) :
    InjOn (u j i) (e j) :=
  fun y hy w hw h => hi (hg _ hy) (hg _ hw)
    ((he j i y hy).symm.trans ((congrArg p h).trans (he j i w hw)))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

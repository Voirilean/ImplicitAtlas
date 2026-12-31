import ImplicitAtlas.Specs.Full.GW.AtlasRegularityChangeDown
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.Basic

noncomputable section
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Basic

private theorem eta_injective {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} (M : Model a k p) :
    Function.Injective M.η := by
  intro y y' he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [M.tnorm, map_sub, he, sub_self]
  simpa only [map_zero, norm_zero] using (M.tnorm 0).symm

theorem proved :
    Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
      Construction data β →
        ∀ A : Finset Idx, ∀ a : StableThickened J β (FinFam data A),
          ∀ k p k₀, max (k + 2) 6 ≤ k₀ →
            ∀ (M : Model a.val k p) (M₀ : Model a.val k₀ 2) (f : Chart M) (f₀ : Chart M₀),
              Function.Surjective (fderiv ℝ f₀.F f₀.center) →
                Function.Surjective (fderiv ℝ f.F f.center)) := by
  intro E X _ _ _ _ M_symp atlas J β D g n hD hhol Idx _ data hC A a k p k₀ hk M M₀ f f₀ hsurj
  have hIncl := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.Basic.proved
    M_symp atlas J β D g n hD hhol Idx data A a k p k₀ hk M M₀
  have hDeriv := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.Basic.proved
    M_symp atlas J β D g n hD hhol Idx data hC A a k p k₀ hk M M₀ f f₀
  have hClosed := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.Basic.proved
    M_symp atlas J β D g n hD hhol Idx data hC A a k p M f
  have hSub : {y : M.Y | M.η y ∈ Set.range M₀.η} ⊆ Set.range (fderiv ℝ f.F f.center) := by
    intro y ⟨y₀, hy₀⟩
    obtain ⟨⟨v, e₀⟩, hv⟩ := hsurj y₀
    obtain ⟨u, hu⟩ := hIncl.1 v
    refine ⟨(u, M.coeff.symm (M₀.coeff e₀)), ?_⟩
    apply eta_injective M
    rw [hDeriv u (M.coeff.symm (M₀.coeff e₀)) v e₀ hu (M.coeff.apply_symm_apply _), hv, hy₀]
  have hDense : Dense (Set.range (fderiv ℝ f.F f.center)) := hIncl.2.mono hSub
  intro y
  have hEq : Set.range (fderiv ℝ f.F f.center) = Set.univ := by
    rw [← hClosed.closure_eq, hDense.closure_eq]
  rw [← Set.mem_range, hEq]
  trivial

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Basic
end

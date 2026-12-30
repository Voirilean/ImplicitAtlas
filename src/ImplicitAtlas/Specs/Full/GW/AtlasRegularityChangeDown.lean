import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

noncomputable section
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Full.GW.AtlasRegularityChangeDown

/-- Sub-target 1: Under `max (k + 2) 6 ≤ k₀`, every `W^{k₀, 2}` direction belongs to the `W^{k, p}`
source model and the `W^{k₀-1, 2}` codomain embeds with dense image into the `W^{k-1, p}` codomain. -/
def InclusionAndDensity : Prop :=
  Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
    ∀ A : Finset Idx, ∀ a : StableThickened J β (FinFam data A),
      ∀ k p k₀, max (k + 2) 6 ≤ k₀ →
        ∀ (M : Model a.val k p) (M₀ : Model a.val k₀ 2),
          (∀ v : M₀.U, M₀.ξ v ∈ Set.range M.ξ) ∧
          Dense {y : M.Y | M.η y ∈ Set.range M₀.η})

/-- Sub-target 2: Derivative compatibility between `(k, p)` and `(k₀, 2)` charts at the center
whenever their source directions and parameter variations agree. -/
def DerivCompat : Prop :=
  Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
    Construction data β →
      ∀ A : Finset Idx, ∀ a : StableThickened J β (FinFam data A),
        ∀ k p k₀, max (k + 2) 6 ≤ k₀ →
          ∀ (M : Model a.val k p) (M₀ : Model a.val k₀ 2) (f : Chart M) (f₀ : Chart M₀)
            (u : M.U) (e : M.E) (v : M₀.U) (e₀ : M₀.E),
            M.ξ u = M₀.ξ v → M.coeff e = M₀.coeff e₀ →
              M.η (fderiv ℝ f.F f.center (u, e)) = M₀.η (fderiv ℝ f₀.F f₀.center (v, e₀)))

/-- Sub-target 3: Closedness of the range of the linearized operator `fderiv ℝ f.F f.center`
for any chart `f : Chart M` (Fredholm property of the linearized vertical operator). -/
def ClosedRange : Prop :=
  Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
    Construction data β →
      ∀ A : Finset Idx, ∀ a : StableThickened J β (FinFam data A),
        ∀ k p, ∀ (M : Model a.val k p) (f : Chart M),
          IsClosed (Set.range (fderiv ℝ f.F f.center)))

end ImplicitAtlas.Full.GW.AtlasRegularityChangeDown
end

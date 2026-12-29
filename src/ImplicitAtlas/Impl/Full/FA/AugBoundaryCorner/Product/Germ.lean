import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Defs
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Unique

/-! A product germ relation, evaluated at its base point. -/

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}
  {I₁ : Finset ι₁} {I₂ : Finset ι₂} {I₃ : Finset ι₃}

/-- A product germ relation holds in particular at the base point. -/
theorem germProd_apply (l : HA.RelativeShuffleLeibniz ℤ)
    (f : C(A₁.Regular I₁ × A₂.Regular I₂, A₃.Regular I₃))
    (y : A₁.Regular I₁) (y' : A₂.Regular I₂) (sgn : ℤ)
    (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ : GA.chartLine A₂ I₂ y' ℤ)
    (v₃ : GA.chartLine A₃ I₃ (f (y, y')) ℤ)
    (H : GermProd l f y y' sgn v₁ v₂ v₃)
    (b₁ : y.val ∉ A₁.charts.bd I₁) (b₂ : y'.val ∉ A₂.charts.bd I₂)
    (b₃ : (f (y, y')).val ∉ A₃.charts.bd I₃) :
    PushesTo f (y, y') (f (y, y'))
      (HA.pointCrossBilinear ℤ l y y' (GA.regDim A₁ I₁) (GA.regDim A₂ I₂)
        (intPart y b₁ v₁) (intPart y' b₂ v₂))
      (sgn • intPart (f (y, y')) b₃ v₃) := by
  obtain ⟨Φ₁, hsec₁, -⟩ := stalkByRelief ι₁ X₁ d₁ A₁ ℤ I₁
  obtain ⟨Φ₂, hsec₂, -⟩ := stalkByRelief ι₂ X₂ d₂ A₂ ℤ I₂
  obtain ⟨Φ₃, hsec₃, -⟩ := stalkByRelief ι₃ X₃ d₃ A₃ ℤ I₃
  obtain ⟨U₁, hy₁, a₁, ha₁⟩ := germ_surj (GA.regularOrientation A₁ I₁ ℤ) y ((Φ₁ y).inv v₁)
  obtain ⟨U₂, hy₂, a₂, ha₂⟩ := germ_surj (GA.regularOrientation A₂ I₂ ℤ) y' ((Φ₂ y').inv v₂)
  obtain ⟨U₃, hy₃, a₃, ha₃⟩ :=
    germ_surj (GA.regularOrientation A₃ I₃ ℤ) (f (y, y')) ((Φ₃ (f (y, y'))).inv v₃)
  have e₁ : (Φ₁ y).hom (HA.openGerm (GA.regularOrientation A₁ I₁ ℤ) U₁ y hy₁ a₁) = v₁ := by
    rw [ha₁]
    exact (Φ₁ y).inv_hom_id_apply v₁
  have e₂ : (Φ₂ y').hom (HA.openGerm (GA.regularOrientation A₂ I₂ ℤ) U₂ y' hy₂ a₂) = v₂ := by
    rw [ha₂]
    exact (Φ₂ y').inv_hom_id_apply v₂
  have e₃ : (Φ₃ (f (y, y'))).hom
      (HA.openGerm (GA.regularOrientation A₃ I₃ ℤ) U₃ (f (y, y')) hy₃ a₃) = v₃ := by
    rw [ha₃]
    exact (Φ₃ (f (y, y'))).inv_hom_id_apply v₃
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ := hsec₁ U₁ a₁ y hy₁
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ := hsec₂ U₂ a₂ y' hy₂
  obtain ⟨K₃, hK₃, hKU₃, c₃, hc₃⟩ := hsec₃ U₃ a₃ (f (y, y')) hy₃
  have r₁ : c₁.Represents y (interior_subset hK₁) v₁ := by
    have h := hc₁ y (interior_subset hK₁)
    rwa [e₁] at h
  have r₂ : c₂.Represents y' (interior_subset hK₂) v₂ := by
    have h := hc₂ y' (interior_subset hK₂)
    rwa [e₂] at h
  have r₃ : c₃.Represents (f (y, y')) (interior_subset hK₃) v₃ := by
    have h := hc₃ (f (y, y')) (interior_subset hK₃)
    rwa [e₃] at h
  exact (H K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂ K₃ hK₃ c₃ r₃).self_of_nhds (interior_subset hK₁)
    (interior_subset hK₂) (interior_subset hK₃) b₁ b₂ b₃ v₁ v₂ v₃ r₁ r₂ r₃

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product
end

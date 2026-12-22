import ImplicitAtlas.Impl.Full.VA.TensorBoundaryCone

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (R : Type) [CommRing R] (B C B' C' V : CochainComplex (ModuleCat.{0} R) ℤ) (u : B ⟶ C) (v : B' ⟶ C')
    (a : HA.tensorCx B V ⟶ B') (b : HA.tensorCx C V ⟶ C')
    (h : a ≫ v = HA.tensorMap u (𝟙 V) ≫ b) :
    ∃ F : HA.tensorCx (HA.cone u) V ⟶ HA.cone v,
      HA.tensorMap (HA.coneIncl u) (𝟙 V) ≫ F = b ≫ HA.coneIncl v ∧
      ∀ (i j : ℤ) (x : B.X (i+1)) (y : C.X i) (z : V.X j),
        F.f (i+j) (HA.tensorIn (HA.cone u) V (i+j) i j rfl ((x,y) ⊗ₜ[R] z)) =
          ((a.f (i+j+1) (HA.tensorIn B V (i+j+1) (i+1) j (by omega) (x ⊗ₜ[R] z)),
            b.f (i+j) (HA.tensorIn C V (i+j) i j rfl (y ⊗ₜ[R] z))) :
              ↥(B'.X (i+j+1)) × ↥(C'.X (i+j))) := by
  exact adjoin_tensor_cone R B C B' C' V u v a b h

end ImplicitAtlas.Full.VA
end

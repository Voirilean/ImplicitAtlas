import ImplicitAtlas.Specs.Full.GW.VerticalRegularity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Main

open ImplicitAtlas.Full.GW.Vertical

/-- 逐点可微且转移行列式为正的图给出连续定向 -/
theorem verify_XT3_GW_REG_ORIENT_CRITERION :
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (S : Set Y), IsOpen S →
      ∀ (m : ℕ) (e : ↥S → PartialHomeomorph Y (EuclideanSpace ℝ (Fin m))),
        (∀ x : ↥S, x.val ∈ (e x).source) →
        (∀ x : ↥S, ∃ U : Set Y, IsOpen U ∧ x.val ∈ U ∧
          ∀ y : ↥S, y.val ∈ U → y.val ∈ (e x).source ∧
            ∃ D : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
              HasFDerivAt (fun v => e y ((e x).symm v)) D (e x y.val) ∧
              0 < LinearMap.det D.toLinearMap) →
        ∃ f : ∀ x : ↥S, ℤ ≃ₗ[ℤ] localLine m x.val, continuousOrientation m S f :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Main.proved

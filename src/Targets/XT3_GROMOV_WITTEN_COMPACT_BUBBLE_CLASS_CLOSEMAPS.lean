import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCloseMaps.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_CLOSEMAPS :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace X] [ChartedSpace E X] (M : ClosedSymplectic E X),
      ∃ N : Set (X × X), IsOpen N ∧ Set.diagonal X ⊆ N ∧
        ∀ {Y : Type} [TopologicalSpace Y] (f g : C(Y, X)),
          (∀ y : Y, (f y, g y) ∈ N) → ContinuousMap.Homotopic f g :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCloseMaps.Basic.proved

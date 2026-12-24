import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import Mathlib.Topology.Separation.Regular

/-!
Domains for a chart pullback (PRA01-CC-DOM): a relatively compact `W` in `U` is sent by a
continuous chart change `Φ : U → V` into a relatively compact open subset of `V`.
-/

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

theorem pullbackDomain :
    ∀ U V : Set PlaneCoord, IsOpen V →
      ∀ Φ : PlaneCoord → PlaneCoord, ContinuousOn Φ U → Set.MapsTo Φ U V →
      ∀ W : Set PlaneCoord, IsChartRelCompact W U →
      ∃ V' : Set PlaneCoord, IsOpen V' ∧ IsChartRelCompact V' V ∧
        Set.MapsTo Φ (closure W) V' := by
  intro U V hV Φ hΦ hmaps W hW
  have hK : IsCompact (Φ '' closure W) := hW.1.image_of_continuousOn (hΦ.mono hW.2)
  have hKV : Φ '' closure W ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    exact hmaps (hW.2 hx)
  obtain ⟨V', ho, hsub, hcl, hc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  exact ⟨V', ho, ⟨hc, hcl⟩, fun x hx => hsub ⟨x, hx, rfl⟩⟩

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

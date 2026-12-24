import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SmoothPoint
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereAttachment.Basic

/-!
# Surjectivity of the pointed universal curve map

Pardon, Definition 9.1.1: every point of the universal curve over the coarse space is the image of
the forgotten marking of some stable curve with one more marked point.  A smooth unmarked point is
marked directly, a marked point receives a rational tail, a node receives a rational bridge.
-/

open ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection

private theorem pointedLift (g n : ℕ) (hg : stableRange g n) (Γ : StableMarked g n)
    (x : Γ.val.curve.C) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      lastImage A s = ⟨Γ, x⟩ := by
  by_cases hx : x ∈ Γ.val.curve.nodes
  · exact SphereAttachment.bridge_lift g n hg Γ x hx
  by_cases hm : x ∈ Set.range Γ.val.mark
  · obtain ⟨i, rfl⟩ := hm
    exact SphereAttachment.tail_lift g n hg Γ i
  exact SmoothPoint.smoothPoint_lift g n hg Γ x hx hm

theorem pointedImageSurjective (g n : ℕ) (hg : stableRange g n)
    (z : UniversalCurve (markedRelation g n)) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage A s) =
        Quotient.mk (UniversalCurve.setoid (markedRelation g n)) z := by
  obtain ⟨Γ, x⟩ := z
  obtain ⟨A, s, h⟩ := pointedLift g n hg Γ x
  exact ⟨A, s, congrArg _ h⟩

end ImplicitAtlas.Full.DM.Impl.UniversalProjection

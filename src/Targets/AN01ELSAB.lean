import ImplicitAtlas.Impl.Full.AN.Floer.SubcurvePieces.BubbleMatching
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation
variable {n k : ℕ} {T : FloerCylinderTree k} {p : FloerMorsePath n k}
    (D : FloerCylinderDeformation T p) (α : GluingParams T.nBubble k)
example (hs : D.Small α) : D.BubbleMatching α :=
  FloerCylinderDeformation.bubbleMatching D α hs
end ImplicitAtlas.Full.AN

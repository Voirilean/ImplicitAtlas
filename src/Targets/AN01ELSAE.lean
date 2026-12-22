import ImplicitAtlas.Impl.Full.AN.Floer.SubcurvePieces.BlockMarking
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation
variable {n k : ℕ} {T : FloerCylinderTree k} {p : FloerMorsePath n k}
    (D : FloerCylinderDeformation T p) (α : GluingParams T.nBubble k)
variable {Orbit : Fin (n+1) → Type} {γ : ∀ i : Fin (k+1), Orbit (p.vertex i)}
    {st : FloerStratum n Orbit} (F : FloerMorseDeformation Orbit p γ st)
example (ha : α.main ∈ F.breakParams) (hb : D.BubbleMatching α)
    (hf : D.GluingFibres α) (r : Fin st.blocks) :
    Function.Injective (F.blockEndClass D α ha r) :=
  FloerMorseDeformation.blockEndClass_injective D α F ha hb hf r
example (ha : α.main ∈ F.breakParams) (hb : D.BubbleMatching α)
    (hf : D.GluingFibres α) (r : Fin st.blocks) (s : Fin 2)
    (q : T.Preimage) (hk : D.Kept α q) (hq : T.IsSmoothPoint q) :
    Quotient.mk (D.sourceSetoid α) ⟨q, hk⟩ ≠ F.blockEndClass D α ha r s :=
  FloerMorseDeformation.smooth_ne_blockEndClass D α F ha hb hf r s q hk hq
end ImplicitAtlas.Full.AN

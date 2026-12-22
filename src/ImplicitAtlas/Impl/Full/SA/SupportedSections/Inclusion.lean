import ImplicitAtlas.Specs.Full.SA.SupportedSections

/-! Enlarging the support gives a subpresheaf inclusion (Pardon A.9.2). -/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [T2Space X]
variable (F : OpenPresheaf R X)

theorem supportedInclusion_isMono (K : KSet X) : Mono (supportedInclusion F K) where
  right_cancellation := by
    intro G a b e
    apply NatTrans.ext
    funext U
    apply (cancel_mono (kernel.ι (Support.away F K U))).mp
    exact NatTrans.congr_app e U

/-- The transition maps in the compact support diagram are monomorphisms. -/
theorem supportedSections_map_mono {K L : KSet X} (h : K ≤ L) :
    Mono ((supportedSections F).map (homOfLE h)) := by
  haveI := supportedInclusion_isMono F K
  constructor
  intro G a b e
  apply (cancel_mono (supportedInclusion F K)).mp
  rw [← supportedInclusion_mono F h, ← Category.assoc, ← Category.assoc, e]

end ImplicitAtlas.Full.SA
end

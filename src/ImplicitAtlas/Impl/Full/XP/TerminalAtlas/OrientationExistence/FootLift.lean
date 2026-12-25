import ImplicitAtlas.Specs.Full.GA.Atlas
import Mathlib

/-!
# Regular lifts of regular footprint points

Pardon, *Implicit atlases and intrinsic virtual fundamental classes*, Definition 3.1.1 (vi) and
(x).  A point of the regular locus of `X_K` lying in the footprint `U_{KL}` has a preimage under
`ψ_{KL}` which lies in the regular locus of `X_L`.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

open ImplicitAtlas.Full.GA

/-- Regular points of `X_K` in the footprint `U_{KL}` lift to regular points of `X_L`, for every
implicit atlas and every inclusion `K ⊆ L` of index sets. -/
def FootprintLiftingLaws : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (K L : Finset ι), K ⊆ L →
    ∀ v : A.Regular K, v.val ∈ A.charts.foot K L →
      ∃ w : A.Regular L, ImplicitAtlas.Full.GA.Foot A.transitions K L w.val v.val

/-- The footprint lifting laws hold: surjectivity of `ψ_{KL}` gives a preimage, and axiom (x)
shows that it is regular. -/
theorem footprintLiftingLaws : FootprintLiftingLaws := by
  intro ι _ X _ _ _ d A K L hKL v hv
  obtain ⟨w₀, hw₀⟩ := A.transitions.surj K L hKL ⟨v.val, hv⟩
  have hfoot : ImplicitAtlas.Full.GA.Foot A.transitions K L w₀.val v.val := ⟨hKL, w₀.property, congrArg Subtype.val hw₀⟩
  exact ⟨⟨w₀.val, (A.lifts K L hKL w₀.val v.val hfoot v.property).1⟩, hfoot⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

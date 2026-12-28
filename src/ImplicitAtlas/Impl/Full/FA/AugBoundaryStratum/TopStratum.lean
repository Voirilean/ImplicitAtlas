import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SqMain
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Sheaf

/-!
# The comparison of Proposition 6.2.3 for a top stratum

When every point lies in the closed stratum of `s`, the projection onto the strata below `s`
followed by (6.2.6) is a quasi-isomorphism: both sides are pure homotopy `K`-sheaves and the map
is bijective at every point.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped TensorProduct DirectSum Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)
  (s : S) (lam : (SA.orientData.line s).carrier ≃ₗ[ℤ] ℤ) (hA : CoboundaryAnticommute SA)

/-- The comparison maps as a map of `K`-presheaves. -/
def gArrow : HA.KArrow (stratumK SA hv R h hA)
    (pushK (isClosed_closedStratum SA.baseStrata s)
      (virtualAbs (closedAtlas SA hv s) R h)) where
  app K := gHom SA hv R h K s lam hA
  naturality K L hKL := gHom_res SA hv R h K hKL s lam hA

theorem gHom_bijective (hs : ∀ x : X, SA.baseStrata.level x ≤ s)
    (hlo : GA.LocallyOrientable SA.atlas) (K : KSet X) (i : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (gHom SA hv R h K s lam hA) i) := by
  have hF := pureK_stratumK SA hv R h hA hlo
  have hG := pureK_pushK (isClosed_closedStratum SA.baseStrata s) _
    (pureK_virtualAbs_closed SA hv R h hlo s)
  refine bijective_of_pure_stalks (gArrow SA hv R h s lam hA) hF hG (fun x j => ?_) K i
  by_cases hj : j = 0
  · subst hj
    have hx : x ∈ closedStratum SA.baseStrata s := hs x
    have hKx : closedK SA ⟨{x}, isCompact_singleton⟩ s =
        ⟨{(⟨x, hx⟩ : ↥(closedStratum SA.baseStrata s))}, isCompact_singleton⟩ := by
      apply Subtype.ext
      ext z
      change z.val ∈ ({x} : Set X) ↔ z ∈ ({⟨x, hx⟩} : Set _)
      rw [Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    have hlo_s : GA.LocallyOrientable (closedAtlas SA hv s) := closed_orientable SA hv hlo s
    obtain ⟨g, hg⟩ := stratumK_cyc SA hv R h hA hlo x
    have ptN : Nonempty (R ≃ₗ[R] (((virtualAbs (closedAtlas SA hv s) R h).obj
        (closedK SA ⟨{x}, isCompact_singleton⟩ s)).homology 0)) := by
      rw [hKx]
      exact abs_point (closedAtlas SA hv s) h hlo_s ⟨x, hx⟩
    obtain ⟨e⟩ := ptN
    obtain ⟨a, ha⟩ := point_gen SA hv R h hlo hA s lam x hx
    exact bijective_of_cyclic _ e g hg a ha
  · haveI : Subsingleton (((stratumK SA hv R h hA).obj
        ⟨{x}, isCompact_singleton⟩).homology j) := hF.2.1 x j hj
    haveI : Subsingleton (((pushK (isClosed_closedStratum SA.baseStrata s)
        (virtualAbs (closedAtlas SA hv s) R h)).obj
          ⟨{x}, isCompact_singleton⟩).homology j) := hG.2.1 x j hj
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end

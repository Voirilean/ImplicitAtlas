import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Cutoff.Main
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Push.Result

/-!
# The two-chart cone: push formula and supported cone

Pardon, arXiv:1309.2370, §2.3.4–5 (pp. 22–24), (2.3.12)–(2.3.16).  This module only forms the
conjunction of the two results established in the sibling modules:

* `pairPushFormula` (`Support.Push.Result`): the global push `atlasTwoPush` is the triple obstruction
  projection on the target summand of the cone of (2.3.12) and vanishes on the shifted source
  summand;
* `pairModel_supportedCone` (`Support.Cutoff.Main`): the compact-support K-presheaf model
  `pairModel A h`, with its identification `pairModelIso A h` with the global cone, realises the
  supported cone: every restriction from the global cone is degreewise surjective and its kernel
  consists exactly of the elements whose `cutSource` and `cutTarget` components vanish.

The hypothesis `Proto A` is carried by the signatures, as in the paper's standing assumption of
§2.3, but is not used by either component.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.PhaseOne

/-- Pardon §§2.3.4–2.3.5: the push formula and the supported cone for a two-chart atlas. -/
theorem pairModel_spec {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X Bool d) (h : Proto A) :
    PairPushFormula A ∧ SupportedCone A (pairModel A h) (pairModelIso A h) :=
  ⟨pairPushFormula A h, pairModel_supportedCone A h⟩

end ImplicitAtlas.PhaseOne
end

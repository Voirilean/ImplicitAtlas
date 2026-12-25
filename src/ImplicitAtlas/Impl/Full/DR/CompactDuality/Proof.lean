import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Impl.Full.DR.DualTriangle.Proof
import ImplicitAtlas.Impl.Full.DR.CompactDual.RoofSquare
import ImplicitAtlas.Impl.Full.DR.CompactDual.RoofAssembly

/-!
# Pardon, Lemma A.9.12 (pp. 133–135): `compactDuality` for a closed pair

This file only assembles the results already proved for the sub-steps:

* `CompactDual.RoofSquare` (the comparison of pairs of `Hom(F,M)` descent data, the strict
  projective lift of the restriction of cochains through the mapping cylinder, and the common
  roof with quasi-isomorphic legs and cone maps);
* `DualTriangle` (the identification of the mapping cone of the dual arrow with `HA.cone` and
  with `Hom` of the relative cochains);
* `CompactDual.RoofAssembly` (the homological comparison and its compatibility with the exact
  triangles, i.e. `triangleRoof`).
-/

open CategoryTheory CochainComplex

noncomputable section

namespace ImplicitAtlas.Full.DR.CompactDuality

open ImplicitAtlas.Full ImplicitAtlas.Full.DR

theorem proved : ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (F : HA.OnCompacts R X) (M : ModuleCat.{0} R) (p : DR.ClosedPair F),
    DR.compactDuality p M := by
  intro R _ X _ _ _ F M p
  haveI : CompactSpace ↥p.Y := isCompact_iff_compactSpace.mp p.closed.isCompact
  obtain ⟨A, B, src, L, hA, hB, hg, P, V, U, k, l, r, a, b, h, g, hl, hr, ha, hb, hki, hkj⟩ :=
    CompactDual.RoofSquare.proved R X F M p
  obtain ⟨_, t, e, ht, he, _⟩ := DR.DualTriangle.proved R P.lift M
  exact ⟨A, B, src, L, hA, hB, hg, P, t, e, ht, he,
    CompactDual.RoofAssembly.proved R _ _ _ _ _ (L.pushforward R) (DR.dualArrow P.lift M)
      (t ≪≫ e) ⟨V, U, k, l, r, a, b, h, g, hl, hr, ha, hb, hki, hkj⟩⟩

end ImplicitAtlas.Full.DR.CompactDuality

end

import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.H1Sphere.Basic

/-!
# PRC05S-GENUS: the Riemann sphere has first rational homology of rank zero

`ImplicitAtlas.Full.AN.RiemannSphere` is `OnePoint ℂ`, i.e. the projective line ℙ¹. We record
that its first rational singular homology module `VFC.HQ 1` has `ℚ`-rank zero:

`Module.finrank ℚ (VFC.HQ 1 RiemannSphere) = 0`.

This is exactly the instance "`componentGenus K = finrank ℚ (VFC.HQ 1 ↥K) / 2 = 0`" of
`MarkedNodes.lean` for a spherical component; it is the topological premise shared by
Pardon, *Implicit atlases and virtual fundamental chains* (Def. 9.1.1: rational tails and
bridges), used by PRC05S-ATTACH to see that attaching a rational tail or bridge does not
change the arithmetic genus, and by PRC05I (uniformization).

## Literature alignment

Hatcher, *Algebraic Topology* (Cambridge University Press, 2002), §2.2 "Mayer–Vietoris
sequences" (`docs/shared/papers/Hatcher-2002-AlgebraicTopology.pdf`, pp. 149–153).
Identify ℙ¹ = ℂ ∪ {∞} with `S²` via the two stereographic charts `z` and `1/z`; this is the
cover of Example 2.46, `S² = A ∪ B` with `A`, `B` open hemispheres (each homeomorphic to `ℂ`,
hence contractible) and `A ∩ B` an open neighbourhood of the equator (homeomorphic to
`ℂˣ = ℂ ∖ {0}`, path connected). The Mayer–Vietoris sequence of the cover in degrees `≤ 1` is

`0 → H₁(A ∪ B) → H₀(A ∩ B) → H₀(A) ⊕ H₀(B) → H₀(A ∪ B) → 0`.

By Prop. 2.8 and Cor. 2.11 (homotopy invariance) `H₁(A) = H₁(B) = 0`; by Prop. 2.7 the
modules `H₀(A ∩ B)`, `H₀(A)`, `H₀(B)`, `H₀(A ∪ B)` are all `ℚ` and the map
`H₀(A ∩ B) → H₀(A) ⊕ H₀(B)` is the diagonal injection, which is injective. Exactness in
degree one therefore forces `H₁(ℙ¹) = 0`, i.e. `finrank ℚ (VFC.HQ 1 ℙ¹) = 0`.

The chain-level implementation of this computation already exists in the project
(`src/ImplicitAtlas/Impl/Full/DM/HolomorphicFlowOrbit/H1Sphere/Basic.lean`):
`H1Sphere.cycle_bounds` shows that in a space covered by two open copies of `ℂ` with
path connected overlap every singular 1-cycle is a boundary (subdivide a 1-simplex into
pieces each lying in one copy — the content of Hatcher Prop. 2.21 — close each piece with
chosen paths from a base point, and fill the resulting loop inside the contractible copy,
`H1Sphere.loop_bounds` and `H1Sphere.good_piece`), and
`ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.finrank_H1_onePoint` instantiates this for
`OnePoint ℂ`. We therefore only transport the result to `RiemannSphere`; no new homological
machinery is introduced here.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereGenus

/-- **The first rational singular homology of the Riemann sphere has rank zero.**

`RiemannSphere = OnePoint ℂ` is covered by the two affine charts (each an open copy of `ℂ`)
with path connected overlap `ℂˣ`, so every singular 1-cycle bounds
(Hatcher 2002, §2.2, Mayer–Vietoris sequences, Example 2.46). This is the statement that
the genus `finrank ℚ (VFC.HQ 1 ·) / 2` of a spherical component vanishes. -/
theorem riemannSphere_genus_zero :
    Module.finrank ℚ (VFC.HQ 1 ImplicitAtlas.Full.AN.RiemannSphere) = 0 :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.finrank_H1_onePoint _ (Homeomorph.refl _)

/-- Any space homeomorphic to the Riemann sphere has first rational homology of rank zero:
the rank only depends on the homeomorphism type (`finrank_H1_onePoint` is stated for any
`X ≃ₜ OnePoint ℂ`). -/
theorem finrank_H1_of_homeoToRiemannSphere {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ ImplicitAtlas.Full.AN.RiemannSphere) :
    Module.finrank ℚ (VFC.HQ 1 X) = 0 :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.finrank_H1_onePoint X e

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereGenus

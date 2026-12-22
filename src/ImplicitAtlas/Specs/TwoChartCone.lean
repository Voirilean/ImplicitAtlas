import ImplicitAtlas.Specs.TwoChartArrow
import ImplicitAtlas.Specs.ChainRegrading

/-!
# The mapping cone of the two-chart arrow and the push to the origin

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, §2.3.4, equation (2.3.12) and the first paragraph of p. 23.

Fix the integer `m`, the common chain-degree offset of the five complexes of (2.3.12)
(in the paper `dim X_{αβ}`, that is `d + a + b`). Each rational relative chain complex
`C_•` is regraded by `chainRegrade m`: the chain group `C_n` sits in cochain degree
`m - n`, and the complex is zero in cochain degrees above `m`.

The signed matrix `twoArrow` of D13 is a chain map between chain complexes. After
regrading it is a morphism of cochain complexes, and `twoCone` is its mapping cone
(Mathlib convention: the cone has `F^{n+1} ⊕ G^n` in degree `n`).

The three-term projection `twoProjection` to the chains supported at the origin
kills `twoArrow` (D13). Hence the pair
`(0, regrade of twoProjection)` satisfies the cocycle condition for `mappingCone.desc`:
the component on the shifted source is the zero cochain of degree `-1`, and the other
component is the regraded projection. This gives `twoConePush`, the zero extension
of the projection over the cone. The comparison isomorphism (2.3.17) is **not** used
or asserted here; only the cancellation of D13 enters.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas

variable {L R Z : Type} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace Z]
  {a b : ℕ} (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b))
  (p : C(L, VFC.Rn a × VFC.Rn b)) (q : C(R, VFC.Rn a × VFC.Rn b))
  (u : C(↥{z : Z | g z = 0} × VFC.Rn b, L))
  (v : C(VFC.Rn a × ↥{z : Z | f z = 0}, R))
  (hu : p.comp u = (obstruction f g).comp (atOne f g))
  (hv : q.comp v = (obstruction f g).comp (atZero f g))
variable (m : ℤ)

/-- The mapping cone of the regraded signed arrow of two charts, (2.3.12). Here `m` is the
common chain-degree offset. In cochain degree `n` it is the sum of the regraded source in
degree `n + 1` and the regraded target in degree `n`. -/
abbrev twoCone : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  CochainComplex.mappingCone ((chainRegrade m).map (twoArrow f g p q u v hu hv))

/-- After regrading, the signed arrow followed by the three-term projection is zero.
This is `twoArrow_projection` transported along the additive functor `chainRegrade m`. -/
theorem twoArrow_regrade_projection :
    (chainRegrade m).map (twoArrow f g p q u v hu hv) ≫
      (chainRegrade m).map (twoProjection f g p q) = 0 := by
  rw [← Functor.map_comp, twoArrow_projection, Functor.map_zero]

/-- The map from the cone to the regraded chains supported at the origin. Its component on
the shifted source is the zero cochain of degree `-1` and its component on the target is the
regraded three-term projection. The cocycle condition is the cancellation
`twoArrow_regrade_projection`. -/
def twoConePush :
    twoCone f g p q u v hu hv m ⟶
      (chainRegrade m).obj (relativeChains {w : VFC.Rn a × VFC.Rn b | w ≠ 0}) :=
  CochainComplex.mappingCone.desc ((chainRegrade m).map (twoArrow f g p q u v hu hv))
    0 ((chainRegrade m).map (twoProjection f g p q))
    (by simp [twoArrow_regrade_projection])

/-- On the target summand the push is the regraded three-term projection. -/
theorem twoConePush_right :
    CochainComplex.mappingCone.inr ((chainRegrade m).map (twoArrow f g p q u v hu hv)) ≫
      twoConePush f g p q u v hu hv m = (chainRegrade m).map (twoProjection f g p q) :=
  CochainComplex.mappingCone.inr_desc _ _ _ _

/-- On the shifted source summand the push is zero: the `-1` component is the zero cochain. -/
theorem twoConePush_left :
    (CochainComplex.mappingCone.inl ((chainRegrade m).map (twoArrow f g p q u v hu hv))).comp
      (CochainComplex.HomComplex.Cochain.ofHom (twoConePush f g p q u v hu hv m))
      (show (-1 : ℤ) + 0 = -1 by rfl) = 0 :=
  CochainComplex.mappingCone.inl_desc _ _ _ _

end ImplicitAtlas
end

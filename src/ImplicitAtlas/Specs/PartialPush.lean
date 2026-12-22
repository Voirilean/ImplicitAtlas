import ImplicitAtlas.Specs.VirtualDiagram

/-!
# Pushforward of the partial virtual cochains to the obstruction space

Pardon, arXiv:1309.2370, Definition 4.2.4 with (4.2.3) (p. 35), and Definition 4.2.5 with
the maps (4.2.7)–(4.2.8) (p. 36), for one fixed finite atlas `A` of virtual dimension `d`
without boundary, with trivial covering groups and constant rational coefficients.

The projection `X_{I,J,A} → E_A`, `(e, t, x) ↦ e` is `deformationObs`.  Over the whole space
(`K = X`) the support complement is exactly the set where the obstruction vector is nonzero:
if `e = 0` then `deformation_base_unique` provides the point of `X` below, so the support over
`X` is `{e = 0}`.  Hence the projection is a map of pairs
`(X_{I,J,A}, X_{I,J,A} ∖ X^X_{I,J,A}) → (E_A, E_A ∖ 0)`, and `partialPush` is the induced map
of relative chains, regraded by `d + dim E_A` on both sides: a class in chain degree `q`
lands in cochain degree `d + dim E_A - q` of the partial virtual cochains and of the
chains of `(E_A, E_A ∖ 0)` alike.  The target is the full obstruction space `E_A` of the atlas,
independent of `I` and `J`; `partialPush` commutes with the structure maps `partialTransition`
of `Specs/VirtualDiagram.lean` (the composite of the pushforward `(4.2.7)` with (4.2.8)).

Not asserted: the compact set is only `K = X`; the orientation identification `C_•(E, I)` of
(4.2.3), the homology `H_•(E, A) ≅ ℚ`, the global map (4.2.12) (which needs the homotopy
colimit) and any quasi-isomorphism statement.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)
  {I J I' J' : Finset ι}

/-- The projection of the deformation space to the obstruction vector. -/
def deformationObs (I J : Finset ι) :
    C(↥(deformation A I J), (a : ι) → VFC.Rn (A.charts.dim a)) where
  toFun p := p.val.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

/-- Over the whole space the complement of the support has a nonzero obstruction vector:
a vanishing vector provides a point of `X` below it by `deformation_base_unique`. -/
theorem deformationObs_pair (I J : Finset ι) :
    Set.MapsTo (deformationObs A I J) (deformationSupport A I J ⟨Set.univ, isCompact_univ⟩)ᶜ
      {w | w ≠ 0} := by
  intro p hp
  show deformationObs A I J p ≠ 0
  intro he
  apply hp
  have he' : p.val.1 = 0 := he
  obtain ⟨x, hx, -⟩ := deformation_base_unique p he'
  exact ⟨he', x, Set.mem_univ x, hx⟩

/-- The pushforward of the partial virtual cochains over the whole space to the chains of
`(E_A, E_A ∖ 0)` along the obstruction vector, regraded in the same way on both sides
(Pardon, (4.2.7) for `K = X`, trivial covering groups). -/
def partialPush (I J : Finset ι) :
    (partialVirtual A I J).obj ⟨Set.univ, isCompact_univ⟩ ⟶
      (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).obj
        (relativeChains {w : (a : ι) → VFC.Rn (A.charts.dim a) | w ≠ 0}) :=
  (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).map
    (relativeMap (deformationSupport A I J ⟨Set.univ, isCompact_univ⟩)ᶜ
      {w | w ≠ 0} (deformationObs A I J) (deformationObs_pair A I J))

/-- The pushforward is compatible with the structure maps of the diagram over the whole
space: the structure map keeps the obstruction vector. -/
theorem partialTransition_push (h : I ⊆ I') (g : I' ⊆ J') (k : J' ⊆ J) :
    partialTransition A h g k ⟨Set.univ, isCompact_univ⟩ ≫ partialPush A I' J' =
      partialPush A I J := by
  unfold partialTransition partialPush
  rw [← CategoryTheory.Functor.map_comp, relativeMap_comp]
  congr 1

end ImplicitAtlas
end

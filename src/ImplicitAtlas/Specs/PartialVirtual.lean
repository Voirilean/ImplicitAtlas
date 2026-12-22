import ImplicitAtlas.Specs.DeformationSpace
import ImplicitAtlas.Specs.ChainRegrading
import ImplicitAtlas.Specs.RelativeChains
import ImplicitAtlas.Specs.TwoChartArrow

/-!
# Virtual cochains without boundary part, as a presheaf on compact sets

Pardon, Definition 4.2.1 and Definition 4.2.5 (4.2.4), pp. 35–36.  We use the
setting of these pages in which there is no boundary, the covering groups are
trivial, and the obstruction space carries a fixed orientation, so that the
orientation coefficients are the constant rational coefficients.

For a finite implicit atlas `A` of virtual dimension `d` and finite subsets `I ⊆ J`
of the index set, `deformation A I J` is the deformation space of D11 and
`deformationSupport A I J K` the part lying over the compact set `K`.  The
partial virtual cochains over `K` are the relative chains of the pair
`(deformation A I J, (deformationSupport A I J K)ᶜ)`, regraded to the cochain degree
`d + dim E_A - q` in chain degree `q`.  When `L ⊆ K` the restriction map is induced by
the identity of the deformation space; it is a map of pairs because the support over
the smaller set `L` is contained in the support over `K`.

When `I ⊄ J` the deformation space is empty (D11), so the complex is zero.  No
descent, purity, or comparison statement is assumed or proved here.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas

/-! ### Relative chains: identities (composition is `relativeMap_comp` of D13) -/

section RelativeFunctoriality

variable {X : Type} [TopologicalSpace X]

/-- The identity map of a pair induces the identity on relative chains. -/
theorem relativeMap_id (S : Set X) (h : Set.MapsTo (ContinuousMap.id X) S S) :
    relativeMap S S (ContinuousMap.id X) h = 𝟙 (relativeChains S) := by
  rw [← cancel_epi (relativeπ S), relativeMap_comm, Category.comp_id]
  have hid : VFC.chainsQ.map (X := TopCat.of X) (Y := TopCat.of X) (ContinuousMap.id X) =
      𝟙 (VFC.chainsQ.obj (TopCat.of X)) := VFC.chainsQ.map_id (TopCat.of X)
  rw [hid, Category.id_comp]

end RelativeFunctoriality

/-! ### The deformation support is monotone in the compact set -/

section Support

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d) (I J : Finset ι)

/-- A smaller compact set has a smaller deformation support. -/
theorem deformationSupport_mono (K L : KSet X) (h : L.1 ⊆ K.1) :
    deformationSupport A I J L ⊆ deformationSupport A I J K := by
  rintro p ⟨hp, x, hx, hf⟩
  exact ⟨hp, x, h hx, hf⟩

/-- Restriction of the identity of the deformation space is a map of pairs. -/
theorem deformationSupport_compl_mapsTo (K L : KSet X) (h : L.1 ⊆ K.1) :
    Set.MapsTo (ContinuousMap.id ↥(deformation A I J))
      (deformationSupport A I J K)ᶜ (deformationSupport A I J L)ᶜ :=
  fun _ hx hy => hx (deformationSupport_mono A I J K L h hy)

/-- The partial virtual cochains of Definition 4.2.5, with no boundary part and
constant rational coefficients, as a presheaf on compact subsets of `X`.  In chain
degree `q` the cochain degree is `d + dim E_A - q`, and chains of negative degree
are replaced by zero. -/
def partialVirtual : KPresheaf X where
  obj K := (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).obj
    (relativeChains (deformationSupport A I J K)ᶜ)
  res K L h := (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).map
    (relativeMap (deformationSupport A I J K)ᶜ (deformationSupport A I J L)ᶜ
      (ContinuousMap.id _) (fun _ hx hy => hx (deformationSupport_mono A I J K L h hy)))
  res_id K := by
    dsimp only
    rw [relativeMap_id]
    exact (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).map_id _
  res_comp K L M h g := by
    dsimp only
    rw [← CategoryTheory.Functor.map_comp, relativeMap_comp]
    rfl

end Support

end ImplicitAtlas
end

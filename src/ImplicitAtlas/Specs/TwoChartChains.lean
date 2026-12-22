import ImplicitAtlas.Specs.TwoChart
import ImplicitAtlas.Specs.RelativeChains

/-! Relative chain maps for Pardon §2.3.4, (2.3.12)–(2.3.16).
The two endpoint inclusions are `atOne` and `atZero`. We work before
introducing the degree shift and the mapping cone. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [Zero W]

/-- Push chains supported on the zero fibre to chains supported at the origin. -/
def obsPush (p : C(Y,W)) :
    relativeChains {y | p y ≠ 0} ⟶ relativeChains {w : W | w ≠ 0} :=
  relativeMap _ _ p (fun _ h => h)

/-- The leg of (2.3.12) along a map to a chart or the deformation space,
using the pullback of the zero fibre as support on the source. -/
def obsLeg (p : C(Y,W)) (j : C(X,Y)) :
    relativeChains {x | p (j x) ≠ 0} ⟶ relativeChains {y | p y ≠ 0} :=
  relativeMap _ _ j (fun _ h => h)

/-- The obstruction pushforward after a leg is the pushforward of the composite.
Thus opposite signs cancel the two contributions from a common endpoint. -/
theorem obsTriangle (p : C(Y,W)) (j : C(X,Y)) :
    obsLeg p j ≫ obsPush p = obsPush (p.comp j) := by
  apply (cancel_epi (relativeπ {x | p (j x) ≠ 0})).mp
  unfold obsLeg obsPush
  rw [← Category.assoc, relativeMap_comm, Category.assoc, relativeMap_comm,
    ← Category.assoc, ← VFC.chainsQ.map_comp]
  exact (relativeMap_comm {x | p (j x) ≠ 0} {w : W | w ≠ 0}
    (p.comp j) (fun _ h => h)).symm

end ImplicitAtlas
end

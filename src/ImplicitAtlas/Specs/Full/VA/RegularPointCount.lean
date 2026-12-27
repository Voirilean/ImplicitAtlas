import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
Lemma 5.2.6 in virtual dimension zero, read on a cone cycle: for an everywhere regular closed
atlas of dimension zero, the pushforward of the class of a cone cycle is the sum of its local
values (compare (7.8.1)–(7.8.2)).

The weight of a point is its local value; no stabilizer factor occurs, because the covering
groups act freely over the regular locus of the empty chart.

Signs do not depend on `dim E`: `obsCross w v` and `pointCross (η w ⊗ v)` both take the factors in
the order `I`, `A ∖ I`, so no `(-1)^{n·m}` appears.  Hand check for one point with `dim E = 1` and
`s t = σ t`: if `η e = k · s_*⁻¹ e` then the pushforward is `k · [E]`.
-/

noncomputable section

namespace ImplicitAtlas.Full.VA

open CategoryTheory
open scoped Classical TensorProduct

/-- `c` is the class of the constant simplex at `y` in degree zero local homology. -/
def IsPtClass (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] (y : M) (n : ℕ)
    (c : (HA.singularPair R ({y}ᶜ : Set M)).homology n) : Prop :=
  n = 0 ∧ ∃ z : (HA.singularPair R ({y}ᶜ : Set M)).cycles n,
    ((HA.singularPair R ({y}ᶜ : Set M)).homologyπ n).hom z = c ∧
    ((HA.singularPair R ({y}ᶜ : Set M)).iCycles n).hom z =
      ((HA.singularPairProj R ({y}ᶜ : Set M)).f n).hom
        (Finsupp.single
          (ContinuousMap.const (↥(SimplexCategory.toTop.obj (SimplexCategory.mk n))) y) (1 : R) :
          HA.singularChain R M n)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- Point count for a closed, everywhere regular atlas of dimension zero. -/
def RegularPointCountStatement : Prop :=
  d = 0 → A.charts.reg ∅ = Set.univ → A.boundary = ∅ → GA.LocallyOrientable A →
  ∀ (u : GA.NormalProductLaws A R)
    (W : (HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
    (int : ∀ (x : X) (I : Finset ι) (y : A.Regular I),
      GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (bdv : ∀ (x : X) (I : Finset ι) (y : GA.BoundaryRegular A I),
      GA.Foot A.transitions ∅ I y.val.val (A.base x) → GA.ObsLine A.lab I R →
      GA.boundaryLine A I y.val y.property R → Prop)
    (r : X → R),
    (∀ x, IsConeValueAt A R h u W x (int x) (bdv x)) →
    (∀ x, ∃ (y : A.Regular ∅) (p : GA.Foot A.transitions ∅ ∅ y.val (A.base x))
        (hy : y.val ∉ A.charts.bd ∅) (w : GA.ObsLine A.lab ∅ R) (c : GA.interiorLine A ∅ y R),
        IsPtClass R (0 : GA.E A.lab ∅) (GA.dimE A.lab ∅) w ∧
        IsPtClass R y (GA.regDim A ∅) c ∧ int x ∅ y p hy w (r x • c)) →
    ∀ (z : ((virtualRel A R h).obj (fullSupport X)).cycles d),
      HEq ((((virtualRel A R h).obj (fullSupport X)).iCycles d).hom z)
        (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).iCycles
          0).hom W).2 →
      ∀ τ : (vectorMinus R A.lab Finset.univ).homology 0 →ₗ[R] R,
        IsObstructionTrace R A.lab τ →
        τ (virtualPushClass A R h
          ((((virtualRel A R h).obj (fullSupport X)).homologyπ d).hom z)) = ∑ᶠ x, r x

end ImplicitAtlas.Full.VA
end

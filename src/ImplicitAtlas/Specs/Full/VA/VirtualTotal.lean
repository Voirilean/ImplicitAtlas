import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualPresheaves
import ImplicitAtlas.Specs.Full.VA.VirtualExtension
import ImplicitAtlas.Specs.Full.VA.GlobalObstructionPush
import ImplicitAtlas.Specs.Full.VA.VirtualScalars
import ImplicitAtlas.Specs.Full.VA.ExteriorDeformationProduct
import ImplicitAtlas.Specs.Full.VA.ExteriorDualLine
import ImplicitAtlas.Impl.Full.VA.VirtualTotal.Product

/-!
Pardon, arXiv:1309.2370v6, (4.2.8)–(4.2.14) and footnote 17 (pp. 34–37).

The assembly of the virtual cochain totals. The presheaves `virtualRel`, `virtualAbs`,
the inclusion `virtualIncl`, the whole-space relative pushforward `virtualPush` and the
enlargement maps `extendVirtualRel`, `extendVirtualAbs` come from the imported modules.
This file adds the diagram relating enlargement to the pushforward and to the fundamental
classes of the obstruction spaces, and records the statements that remain to be proved.
-/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Fundamental classes under the product of the obstruction chains -/

section Product
variable (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
  (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S]

/-- The fundamental classes of the two obstruction factors multiply to the fundamental
class of the whole obstruction space. To be proved. -/
def EnlargementFundamentalStatement : Prop :=
  GA.UnitsAt L R →
    ∀ (a : (vectorChains R (L.restrict S) Finset.univ).cycles
        (GA.dimE (L.restrict S) Finset.univ))
      (b : (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).cycles
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))),
      IsVectorFundamental R (L.restrict S) Finset.univ
          (((vectorChains R (L.restrict S) Finset.univ).homologyπ _).hom a) →
      IsVectorFundamental R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
          (((vectorChains R L
              (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ _).hom b) →
      ∃ c : (vectorChains R L Finset.univ).cycles (GA.dimE L Finset.univ),
        ((vectorChains R L Finset.univ).iCycles _).hom c =
          HA.relCast R (congrArg (vectorChains R L Finset.univ).X (adjoin_dimE L S))
            (vectorChainProduct R L S _ _
              (((vectorChains R (L.restrict S) Finset.univ).iCycles _).hom a)
              (((vectorChains R L
                (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles _).hom b)) ∧
        IsVectorFundamental R L Finset.univ
          (((vectorChains R L Finset.univ).homologyπ _).hom c)

end Product

/-! ## Enlargement and the relative pushforward -/

section Push
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R]
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)

variable (h : GA.UnitsAt A.lab R) (u : GA.UnitsAt (A.restrict S g).lab R)

/-- The enlargement square (4.2.14) over the pushforwards (4.2.12) on the hocolimits.
The sign is the Koszul sign of the shift by the virtual dimension. To be proved. -/
def EnlargementPushStatement : Prop :=
  ∀ (n i j : ℤ) (hij : i + j = n)
    (x : ((virtualRel (A.restrict S g) R u).obj (fullSupport X)).X (d + i))
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j),
    ((virtualPush A R h).f n).hom
        (((extendVirtualRel A R h S g u (fullSupport X)).f (d + n)).hom
          (HA.tensorIn ((virtualRel (A.restrict S g) R u).obj (fullSupport X))
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (d + n) (d + i) j (by omega) (x ⊗ₜ[R] z))) =
      HA.shiftSign R (d * j) •
        ((vectorProduct R A.lab S).f n).hom
          (HA.tensorIn (vectorMinus R (A.restrict S g).lab Finset.univ)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (((virtualPush (A.restrict S g) R u).f i).hom x ⊗ₜ[R] z))

end Push

/-! ## The statements still to be proved -/

/-- Everything claimed at the end of Definition 4.2.7 and around (4.2.14) that this stage
states without proof: degreewise freeness, base change, and the compatibility of the
enlargement with the pushforward and with the fundamental classes. -/
def VirtualTotalStatement {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) : Prop :=
  VirtualFreeStatement A R ∧ VirtualBaseChangeStatement A R h ∧
    (∀ (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
      (u : GA.UnitsAt (A.restrict S g).lab R), EnlargementPushStatement A R S g h u) ∧
    (∀ (S : Set ι) [Fintype ↥S], GA.RestrictionValid A S →
      EnlargementFundamentalStatement R A.lab S)

end ImplicitAtlas.Full.VA
end

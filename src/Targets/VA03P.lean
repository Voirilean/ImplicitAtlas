import ImplicitAtlas.Specs.Full.VA.GlobalObstructionPush

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (I : Finset ι) :
    Offset.translateMap d (HA.vertexIncl (relDiagram A R h (fullSupport X)) I) ≫ virtualPush A R h =
      transitionWeight A.lab R h I ∅ • partialPush A R I I := by
  exact virtualPush_vertex A R h I
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (q : ℤ) (p : ℕ) (x : HA.flagColumn (relDiagram A R h (fullSupport X)) (p+1) (d+q+((p+1 : ℕ) : ℤ))) :
    (virtualPush A R h).f q
      (HA.flagSumIn (relDiagram A R h (fullSupport X)) (p+1) (d+q) x) = 0 := by
  exact virtualPush_positive A R h q p x
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (I J : Finset ι) (e : I ⊆ J) (q : ℤ) (x : ((partialRel A R I J).obj (fullSupport X)).X (d+q)) :
    ((partialPush A R J J).f q).hom
        ((((relTransfer A R I J e (Finset.Subset.refl J) (Finset.Subset.refl J)).app
          (fullSupport X)).f (d+q)).hom x) -
      ((partialPush A R I I).f q).hom
        (transitionWeight A.lab R h J I •
          ((((relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) e).app
            (fullSupport X)).f (d+q)).hom x)) =
      (1 - transitionWeight A.lab R h J I) • ((partialPush A R I J).f q).hom x := by
  exact raw_edge_defect A R h I J e q x

end ImplicitAtlas.Full.VA
end

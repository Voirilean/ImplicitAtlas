import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.TensorQiso

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_TQISO :
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R),
    ImplicitAtlas.Full.HA.homK (ImplicitAtlas.Full.VA.virtualRel A R hU) ∧
      ImplicitAtlas.Full.HA.CompactCech.lowerVanishing (ImplicitAtlas.Full.VA.virtualRel A R hU)) →
  (∀ {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {R : Type} [CommRing R] {F G : ImplicitAtlas.Full.HA.KComplex R X}
    (u : ImplicitAtlas.Full.HA.KArrow F G),
    ImplicitAtlas.Full.HA.homK F → ImplicitAtlas.Full.HA.homK G →
    ImplicitAtlas.Full.HA.CompactCech.lowerVanishing F →
    ImplicitAtlas.Full.HA.CompactCech.lowerVanishing G →
    (∀ (x : X) (i : ℤ), Function.Bijective
      (HomologicalComplex.homologyMap (u.app ⟨{x}, isCompact_singleton⟩) i)) →
    ∀ (K : ImplicitAtlas.KSet X) (i : ℤ),
      Function.Bijective (HomologicalComplex.homologyMap (u.app K) i)) →
  ((∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) {x : X} {I J K : Finset ι},
      I ⊆ J → J ⊆ K →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x I →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x K →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x J) ∧
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R) (x : X),
      ∃ M : Finset ι,
        ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x M ∧
        (∀ I : Finset ι, ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x I → I ⊆ M) ∧
        ImplicitAtlas.Full.HA.isQuasiIso
          (ImplicitAtlas.Full.HA.vertexIncl
            (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) M)) ∧
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R) (x : X)
      {a b : Finset ι},
      a ⊆ b →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x a →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x b →
      ImplicitAtlas.Full.HA.isQuasiIso
        (ImplicitAtlas.Full.HA.vertexIncl
          (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) b) →
      ImplicitAtlas.Full.HA.isQuasiIso
        (ImplicitAtlas.Full.HA.vertexIncl
          (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) a)) ∧
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) (S : Set ι) [Fintype ↥S]
      (g : ImplicitAtlas.Full.GA.RestrictionValid A S) (x : X) (I : Finset ↥S),
      x ∈ (A.restrict S g).regularImage I ↔
        x ∈ A.regularImage (ImplicitAtlas.Full.GA.upSet S I))) →
  ∀ {Z : ImplicitAtlas.Full.FA.SemiBase.{0}} {P : ImplicitAtlas.Full.FA.Generators.{0, 0} Z}
    {D : ImplicitAtlas.Full.FA.FlowCategoryDiagram Z P}
    {A : ImplicitAtlas.Full.FA.CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : ImplicitAtlas.Full.FA.AugmentedFlow.AugmentationData A R)
    (t : ImplicitAtlas.Full.FA.FlowTriple P) {s u' u : D.X.Strata t}
    (hs : s ≤ u') (h : u' ≤ u),
    let Q := ImplicitAtlas.Full.FA.AugmentedFlow.closedA data t hs
    let S := Set.range (ImplicitAtlas.Full.FA.restrIdx A.index h)
    let g := data.restrValid t s u u' hs h
    let B := Q.restrict S g
    let uB : ImplicitAtlas.Full.GA.UnitsAt B.lab R := fun a => data.units t u' a.val
    let X := ↥(ImplicitAtlas.Full.VA.closedStratum (A.atlas t u').baseStrata ⟨s, hs⟩)
    ImplicitAtlas.Full.HA.isQuasiIso
      ((ImplicitAtlas.Full.FA.AugmentedFlow.tensorCycle
          ((ImplicitAtlas.Full.VA.virtualRel B R uB).obj
            (ImplicitAtlas.Full.VA.fullSupport X))
          (ImplicitAtlas.Full.VA.vectorMinus R Q.lab
            (Finset.univ \ ImplicitAtlas.Full.GA.upSet S Finset.univ))
          (data.restrCycle t u' u h).val (data.restrCycle t u' u h).closed) ≫
        (ImplicitAtlas.Full.VA.extendVirtualRel Q R (data.units t u') S g uB
          (ImplicitAtlas.Full.VA.fullSupport X))) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.enlargeRel_quasiIso

end

import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Adjoin
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Subposet
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.LocalGen
import ImplicitAtlas.Specs.Full.VA.VirtualExtension
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

/-!
Pardon, arXiv:1309.2370v6, (4.2.14) and Lemma 4.3.1: after multiplying by the fundamental cycle of
the new obstruction coordinates, the enlargement map of relative virtual cochain colimits is a
quasi-isomorphism.  On stalks the two homotopy colimits are computed by vertices of good sets of
charts, where the map is the vertex enlargement of (4.2.13).
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

private lemma tensorCycle_natural {R : Type} [CommRing R] {C C' V : HA.ComplexOf R} (f : C ⟶ C')
    (z : V.X 0) (hz : (V.d 0 1).hom z = 0) :
    f ≫ tensorCycle C' V z hz = tensorCycle C V z hz ≫ HA.tensorMap f (𝟙 V) := by
  ext n x
  change HA.tensorIn C' V n n 0 (add_zero n) ((f.f n).hom x ⊗ₜ[R] z) =
    HA.tensorMapAux f (𝟙 V) n (HA.tensorIn C V n n 0 (add_zero n) (x ⊗ₜ[R] z))
  rw [HA.tensorMapAux_in]
  rfl

private lemma isQuasiIso_of_comp_left {R : Type} [CommRing R] {C D E : HA.ComplexOf R}
    {a : C ⟶ D} {b : D ⟶ E} (ha : HA.isQuasiIso a) (hab : HA.isQuasiIso (a ≫ b)) :
    HA.isQuasiIso b := by
  intro q
  have h := hab q
  rw [HomologicalComplex.homologyMap_comp] at h
  exact (Function.Bijective.of_comp_iff _ (ha q)).mp h

/-- **(4.2.14)**: enlargement after multiplication by the fundamental cycle is a
quasi-isomorphism of relative virtual cochains, given descent, the stalk criterion and the
properties of good sets of charts. -/
theorem enlargeRel_quasiIso
    (hHomK : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (hU : GA.UnitsAt A.lab R),
      HA.homK (VA.virtualRel A R hU) ∧ HA.CompactCech.lowerVanishing (VA.virtualRel A R hU))
    (hStalk : ∀ {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      {R : Type} [CommRing R] {F G : HA.KComplex R X} (u : HA.KArrow F G),
      HA.homK F → HA.homK G → HA.CompactCech.lowerVanishing F →
      HA.CompactCech.lowerVanishing G →
      (∀ (x : X) (i : ℤ), Function.Bijective
        (HomologicalComplex.homologyMap (u.app ⟨{x}, isCompact_singleton⟩) i)) →
      ∀ (K : ImplicitAtlas.KSet X) (i : ℤ),
        Function.Bijective (HomologicalComplex.homologyMap (u.app K) i))
    (hGood : (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
        (A : GA.Atlas X ι d) {x : X} {I J K : Finset ι},
        I ⊆ J → J ⊆ K → Good A x I → Good A x K → Good A x J) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
        (A : GA.Atlas X ι d) (hU : GA.UnitsAt A.lab R) (x : X),
        ∃ M : Finset ι, Good A x M ∧ (∀ I : Finset ι, Good A x I → I ⊆ M) ∧
          HA.isQuasiIso (HA.vertexIncl (VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) M)) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
        (A : GA.Atlas X ι d) (hU : GA.UnitsAt A.lab R) (x : X) {a b : Finset ι},
        a ⊆ b → Good A x a → Good A x b →
        HA.isQuasiIso (HA.vertexIncl (VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) b) →
        HA.isQuasiIso (HA.vertexIncl (VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) a)) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
        (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S]
        (g : GA.RestrictionValid A S) (x : X) (I : Finset ↥S),
        x ∈ (A.restrict S g).regularImage I ↔ x ∈ A.regularImage (GA.upSet S I))) :
    ∀ {Z : FA.SemiBase.{0}} {P : FA.Generators.{0, 0} Z}
      {D : FA.FlowCategoryDiagram Z P}
      {A : FA.CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : FA.AugmentedFlow.AugmentationData A R)
      (t : FA.FlowTriple P) {s u' u : D.X.Strata t}
      (hs : s ≤ u') (h : u' ≤ u),
      let Q := FA.AugmentedFlow.closedA data t hs
      let S := Set.range (FA.restrIdx A.index h)
      let g := data.restrValid t s u u' hs h
      let B := Q.restrict S g
      let uB : GA.UnitsAt B.lab R := fun a => data.units t u' a.val
      let X := ↥(VA.closedStratum (A.atlas t u').baseStrata ⟨s, hs⟩)
      HA.isQuasiIso
        ((FA.AugmentedFlow.tensorCycle
            ((VA.virtualRel B R uB).obj (VA.fullSupport X))
            (VA.vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ))
            (data.restrCycle t u' u h).val (data.restrCycle t u' u h).closed) ≫
          (VA.extendVirtualRel Q R (data.units t u') S g uB (VA.fullSupport X))) := by
  intro Z P D A _ R _ data t s u' u hs h
  intro Q S g B uB X
  obtain ⟨-, hMax, hSub, hRes⟩ := hGood
  let z := data.restrCycle t u' u h
  have hQ := data.units t u'
  let U : HA.KArrow (VA.virtualRel B R uB) (VA.virtualRel Q R (data.units t u')) :=
    { app := fun K => tensorCycle ((VA.virtualRel B R uB).obj K)
          (VA.vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ)) z.val z.closed ≫
        VA.extendVirtualRel Q R (data.units t u') S g uB K
      naturality := fun K L hKL => by
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ VA.extendVirtualRel Q R (data.units t u') S g uB L)
          (tensorCycle_natural _ z.val z.closed)).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (tensorCycle _ _ z.val z.closed ≫ ·)
          (VA.extendVirtualRel_res Q R (data.units t u') S g uB K L hKL)).trans ?_
        exact (Category.assoc _ _ _).symm }
  have hstalk : ∀ x : X, HA.isQuasiIso (U.app ⟨{x}, isCompact_singleton⟩) := by
    intro x
    obtain ⟨N, hN, -, hNq⟩ := hMax B uB x
    obtain ⟨M, hM, hMmax, hMq⟩ := hMax Q (data.units t u') x
    have hNreg : x ∈ B.regularImage N :=
      (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.mem_regularImage_iff_good
        B N x).mpr hN
    have hUp : x ∈ Q.regularImage (GA.upSet S N) := (hRes Q S g x N).mp hNreg
    have hUpGood : Good Q x (GA.upSet S N) :=
      (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.mem_regularImage_iff_good
        Q _ x).mp hUp
    have hUq := hSub Q (data.units t u') x (hMmax _ hUpGood) hUpGood hM hMq
    have hAd := adjoin_quasiIso Q R (data.units t u') S g N x hNreg z
    have key : HA.vertexIncl (VA.relDiagram B R uB ⟨{x}, isCompact_singleton⟩) N ≫
          U.app ⟨{x}, isCompact_singleton⟩ =
        (tensorCycle _ _ z.val z.closed ≫
            VA.adjoinRel Q R S g N N (Finset.Subset.refl N) ⟨{x}, isCompact_singleton⟩) ≫
          HA.vertexIncl (VA.relDiagram Q R (data.units t u') ⟨{x}, isCompact_singleton⟩)
            (GA.upSet S N) := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ VA.extendVirtualRel Q R (data.units t u') S g uB
          ⟨{x}, isCompact_singleton⟩)
        (tensorCycle_natural (HA.vertexIncl (VA.relDiagram B R uB ⟨{x}, isCompact_singleton⟩) N)
          z.val z.closed)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (tensorCycle _ _ z.val z.closed ≫ ·)
        (VA.extendVirtualRel_vertex Q R (data.units t u') S g uB
          ⟨{x}, isCompact_singleton⟩ N)).trans ?_
      exact (Category.assoc _ _ _).symm
    refine isQuasiIso_of_comp_left hNq ?_
    rw [key]
    exact isQuasiIso_comp hAd hUq
  have hB := hHomK B R uB
  have hQQ := hHomK Q R (data.units t u')
  intro q
  exact hStalk U hB.1 hQQ.1 hB.2 hQQ.2 (fun x i => hstalk x i) (VA.fullSupport X) q

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

end

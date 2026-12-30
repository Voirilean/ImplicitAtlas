import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Extend.Enlarge
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsFace

/-! Pardon (4.2.14) as a map of interval diagrams after insertion of a closed cycle. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open VA AugmentedFlow Enlarge
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000

variable {R : Type} [CommRing R]

theorem tensorCycleNatural {C D W : HA.ComplexOf R} (f : C ⟶ D)
    (z : W.X 0) (hz : (W.d 0 1).hom z = 0) :
    f ≫ tensorCycle D W z hz = tensorCycle C W z hz ≫ HA.tensorMap f (𝟙 W) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (HA.tensorMapAux_in f (𝟙 W) n n 0 (add_zero n) x z).symm

section
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {S : Set κ} [Fintype ↥S]
  {g : GA.RestrictionValid Q S} (φ : AtlasMap P (Q.restrict S g))
  (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
  (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
  (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom z = 0)

def extendD : HA.DiagramHom (relDiagram (Q.restrict S g) R (adjoinUnits Q R S g hQ) (fullSupport Y))
    (comapDiagram (upEmbedding S) (upEmbedding S).strictMono (relDiagram Q R hQ (fullSupport Y))) where
  app I J h := tensorCycle _ _ z hz ≫ adjoinRel Q R S g I J h (fullSupport Y)
  naturality {I J K L} h i l r := by
    rw [← Category.assoc, tensorCycleNatural, Category.assoc,
      adjoinRel_weighted Q R S g I J h hQ (fullSupport Y) K L l i r, Category.assoc]
    rfl

omit [Fintype ι] [Fintype κ] [Fintype ↥S] in
theorem enlStrict : StrictMono (enlI φ) :=
  (upEmbedding S).strictMono.comp φ.intervalEmb.strictMono

def growD : HA.DiagramHom (relDiagram P R hP (fullSupport X))
    (comapDiagram (enlI φ) (enlStrict φ) (relDiagram Q R hQ (fullSupport Y))) :=
  (relDiagramTransport φ R hP (adjoinUnits Q R S g hQ)).comp
    (comapHom φ.intervalEmb φ.intervalEmb.strictMono (extendD hQ z hz))

theorem growD_apply (I J : Finset ι) (h : I ⊆ J) (n : ℤ)
    (x : ((partialRel P R I J).obj (fullSupport X)).X n) :
    (((growD φ hP hQ z hz).app I J h).f n).hom x = enlMap R φ z I J h n x := rfl

theorem growD_eq :
    virtualTransport φ R hP (adjoinUnits Q R S g hQ) ≫ tensorCycle _ _ z hz ≫
        extendVirtualRel Q R hQ S g (adjoinUnits Q R S g hQ) (fullSupport Y) =
      HA.totalMap (growD φ hP hQ z hz) ≫
        reindexTotal (enlI φ) (enlStrict φ) (relDiagram Q R hQ (fullSupport Y)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine flagSum_ext (relDiagram P R hP (fullSupport X)) n _ _ fun p σ y => ?_
  refine (enl_flag R φ z hP hQ hz p n σ y).trans ?_
  change _ = reindexSum (enlI φ) (enlStrict φ) (relDiagram Q R hQ (fullSupport Y)) n
    (HA.flagSumMap (growD φ hP hQ z hz) n (HA.flagSumIn _ p n (HA.flagIn _ p (n+p) σ y)))
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  rfl
end

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end

import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.SStar.Extend

/-!
Naturality of the maps (4.2.12) on the terms of the augmented complexes (Pardon,
arXiv:1309.2370v6, (7.3.10)): compatibility with the pushforward between closed strata and with
the enlargement of the atlas.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) (t : FlowTriple P)

theorem extend_pushApp {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u) :
    AugmentedFlow.shiftMap (AugmentedFlow.shiftMap (extendMap data t hs h) (s.codim : ℤ))
        (-t.vdim) ≫ pushApp data t hs =
      pushApp data t (hs.trans h) ≫ obsMap data t h := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have d₀ : (A.atlas t u).baseStrata.dim ⟨s, hs.trans h⟩ = t.vdim - (s.codim : ℤ) := by
    rw [A.baseStrata_eq]
    exact D.stratification_dim t s
  have d₁ : (A.atlas t u').baseStrata.dim ⟨s, hs⟩ = t.vdim - (s.codim : ℤ) := by
    rw [A.baseStrata_eq]
    exact D.stratification_dim t s
  exact virtualPush_enlarge (closedA data t (hs.trans h)) (closedA data t hs)
    (Set.range (restrIdx A.index h)) (data.restrValid t s u u' hs h) (restrMap data t hs h)
    (data.units t u) (data.units t u') (data.restrCycle t u' u h).val
    (data.restrCycle t u' u h).closed q (q - -t.vdim - (s.codim : ℤ)) (by omega) (by omega) x

theorem sStarTerms :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentationData A R) (t : FlowTriple P),
      (∀ {s s' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u),
        AugmentedFlow.shiftMap (pushMap data t h h') (-t.vdim) ≫ pushApp data t h' =
          pushApp data t (h.trans h')) ∧
      (∀ {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u),
        AugmentedFlow.shiftMap (AugmentedFlow.shiftMap (extendMap data t hs h) (s.codim : ℤ))
            (-t.vdim) ≫ pushApp data t hs =
          pushApp data t (hs.trans h) ≫ obsMap data t h) :=
  fun data t =>
    ⟨fun h h' => push_pushApp data t h h', fun hs h => extend_pushApp data t hs h⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence

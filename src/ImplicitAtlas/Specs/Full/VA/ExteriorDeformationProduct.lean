import ImplicitAtlas.Impl.Full.VA.ExteriorDeformationProduct.Basic
import ImplicitAtlas.Specs.Full.VA.AdjoinObstructions
import ImplicitAtlas.Specs.Full.VA.BoundaryPartial

/-!
Pardon, arXiv:1309.2370v6, (4.2.1), (4.2.4)–(4.2.5) and (4.2.13): the actual exterior product
of the enlargement of the atlas, on the deformation space and on its atlas boundary.

Old twisted chains are multiplied with the invariant twisted chains of the new obstruction
coordinates and pushed forward along `extendDeformation`.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S]
  (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J)

/-- The degree of the enlarged atlas is the old degree plus the new dimension. -/
theorem adjoin_degree :
    (d + (GA.dimE A.lab Finset.univ : ℤ)) =
      (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) +
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) := by
  change (d + (GA.dimE A.lab Finset.univ : ℤ)) =
    (d + (GA.dimE (A.lab.restrict S) Finset.univ : ℤ)) +
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
  rw [← adjoin_dimE A.lab S]
  push_cast
  ring

/-- The action of the old group on the old deformation space. -/
def adjoinOldAct (γ : GA.Gamma (A.lab.restrict S) Finset.univ) :
    C(↥(deform (A.restrict S g) I J), ↥(deform (A.restrict S g) I J)) :=
  ⟨deformAct (A.restrict S g) I J γ, continuous_deformAct (A.restrict S g) I J γ⟩

/-- The action of the full group on the enlarged deformation space. -/
def adjoinNewAct (γ : GA.Gamma A.lab Finset.univ) :
    C(↥(deform A (GA.upSet S I) (GA.upSet S J)), ↥(deform A (GA.upSet S I) (GA.upSet S J))) :=
  ⟨deformAct A (GA.upSet S I) (GA.upSet S J) γ,
    continuous_deformAct A (GA.upSet S I) (GA.upSet S J) γ⟩

theorem adjoinOldAct_mapsTo (K : KSet X) (γ : GA.Gamma (A.lab.restrict S) Finset.univ) :
    Set.MapsTo (adjoinOldAct A S g I J γ) (supp (A.restrict S g) I J K)ᶜ
      (supp (A.restrict S g) I J K)ᶜ :=
  fun p hp h => hp ((deformAct_mem_supp_iff (A.restrict S g) I J γ K p).mp h)

theorem adjoinNewAct_mapsTo (K : KSet X) (γ : GA.Gamma A.lab Finset.univ) :
    Set.MapsTo (adjoinNewAct A S I J γ) (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ
      (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ :=
  fun p hp h => hp ((deformAct_mem_supp_iff A _ _ γ K p).mp h)

theorem extendDeformation_mapsTo (K : KSet X) :
    Set.MapsTo (extendDeformation A S g I J e)
      (HA.relativeShuffleSet (supp (A.restrict S g) I J K)ᶜ
        ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
      (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ := by
  rintro ⟨p, v⟩ hz h
  have h' := (extendDeformation_supp A S g I J e p v K).mp h
  rcases hz with hz | hz
  · exact hz.1 h'.1
  · exact hz.2 h'.2

/-- (4.2.13) on the deformation space. -/
def adjoinRel (K : KSet X) :
    HA.tensorCx ((partialRel (A.restrict S g) R I J).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶
      (partialRel A R (GA.upSet S I) (GA.upSet S J)).obj K :=
  DeformationProduct.productMap R A.lab S (supp (A.restrict S g) I J K)ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J K)
    (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J K)
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e K)
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)

theorem adjoinRel_res (K L : KSet X) (u : L.1 ⊆ K.1) :
    HA.tensorMap ((partialRel (A.restrict S g) R I J).res K L u)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinRel A R S g I J e L = adjoinRel A R S g I J e K ≫
      (partialRel A R (GA.upSet S I) (GA.upSet S J)).res K L u := by
  have h := DeformationProduct.productMap_natural R A.lab S
    (supp (A.restrict S g) I J K)ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J K)
    (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J K)
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e K)
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)
    (supp (A.restrict S g) I J L)ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J L)
    (supp A (GA.upSet S I) (GA.upSet S J) L)ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J L)
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e L)
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)
    (ContinuousMap.id _)
    (fun _ hp hx => hp (supp_mono (A.restrict S g) I J K L u hx))
    (ContinuousMap.id _)
    (fun _ hp hx => hp (supp_mono A (GA.upSet S I) (GA.upSet S J) K L u hx))
    (fun _ _ => rfl)
    (twistedRestrict (A.restrict S g) R I J K L u)
    (twistedRestrict A R (GA.upSet S I) (GA.upSet S J) K L u)
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [CategoryTheory.Functor.map_id] at h
  exact h.symm

theorem adjoinRel_transfer (K : KSet X) (I' J' : Finset ↥S) (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) :
    HA.tensorMap ((relTransfer (A.restrict S g) R I J a b c).app K)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinRel A R S g I' J' b K = adjoinRel A R S g I J e K ≫
      (relTransfer A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a) (GA.upSet_subset b)
        (GA.upSet_subset c)).app K := by
  have h := DeformationProduct.productMap_natural R A.lab S
    (supp (A.restrict S g) I J K)ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J K)
    (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J K)
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e K)
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)
    (supp (A.restrict S g) I' J' K)ᶜ
    (adjoinOldAct A S g I' J') (adjoinOldAct_mapsTo A S g I' J' K)
    (supp A (GA.upSet S I') (GA.upSet S J') K)ᶜ
    (adjoinNewAct A S I' J') (adjoinNewAct_mapsTo A S I' J' K)
    (extendDeformation A S g I' J' b) (extendDeformation_mapsTo A S g I' J' b K)
    (fun γ p v => extendDeformation_equivariant A S g I' J' b p v γ)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)
    (deformMap (A.restrict S g) I J a b c)
    (fun p hp hx => hp ((deformMap_mem_supp_iff (A.restrict S g) I J a b c K p).mp hx))
    (deformMap A (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a) (GA.upSet_subset b)
      (GA.upSet_subset c))
    (fun p hp hx => hp ((deformMap_mem_supp_iff A _ _ (GA.upSet_subset a) (GA.upSet_subset b)
      (GA.upSet_subset c) K p).mp hx))
    (fun p v => (extendDeformation_natural A S g I J e p v a b c).symm)
    (twistedTransfer (A.restrict S g) R I J a b c K)
    (twistedTransfer A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a) (GA.upSet_subset b)
      (GA.upSet_subset c) K)
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [CategoryTheory.Functor.map_id] at h
  exact h.symm

/-- The action of the old group on the old boundary part. -/
def adjoinOldEdgeAct (γ : GA.Gamma (A.lab.restrict S) Finset.univ) :
    C(↥(boundaryPart (A.restrict S g) I J), ↥(boundaryPart (A.restrict S g) I J)) :=
  boundaryAct (A.restrict S g) I J γ

/-- The action of the full group on the enlarged boundary part. -/
def adjoinNewEdgeAct (γ : GA.Gamma A.lab Finset.univ) :
    C(↥(boundaryPart A (GA.upSet S I) (GA.upSet S J)),
      ↥(boundaryPart A (GA.upSet S I) (GA.upSet S J))) :=
  boundaryAct A (GA.upSet S I) (GA.upSet S J) γ

/-- The extension of (4.2.1) restricted to the atlas boundary. -/
def extendBoundary :
    C(↥(boundaryPart (A.restrict S g) I J) ×
        GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι),
      ↥(boundaryPart A (GA.upSet S I) (GA.upSet S J))) :=
  ⟨fun z => ⟨extendDeformation A S g I J e (z.1.val,z.2), z.1.property⟩, by fun_prop⟩

theorem adjoinOldEdgeAct_mapsTo (K : KSet X) (γ : GA.Gamma (A.lab.restrict S) Finset.univ) :
    Set.MapsTo (adjoinOldEdgeAct A S g I J γ) (boundarySupport (A.restrict S g) I J K)ᶜ
      (boundarySupport (A.restrict S g) I J K)ᶜ :=
  fun p hp h => hp ((deformAct_mem_supp_iff (A.restrict S g) I J γ K p.val).mp h)

theorem adjoinNewEdgeAct_mapsTo (K : KSet X) (γ : GA.Gamma A.lab Finset.univ) :
    Set.MapsTo (adjoinNewEdgeAct A S I J γ)
      (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ
      (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ :=
  fun p hp h => hp ((deformAct_mem_supp_iff A _ _ γ K p.val).mp h)

theorem extendBoundary_mapsTo (K : KSet X) :
    Set.MapsTo (extendBoundary A S g I J e)
      (HA.relativeShuffleSet (boundarySupport (A.restrict S g) I J K)ᶜ
        ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
      (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ := by
  rintro ⟨p, v⟩ hz h
  have h' := (extendDeformation_supp A S g I J e p.val v K).mp h
  rcases hz with hz | hz
  · exact hz.1 h'.1
  · exact hz.2 h'.2

theorem extendBoundary_equivariant (γ : GA.Gamma A.lab Finset.univ)
    (p : ↥(boundaryPart (A.restrict S g) I J))
    (v : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) :
    extendBoundary A S g I J e
        (adjoinOldEdgeAct A S g I J (Adjoin.oldGroup S A.lab γ) p,
          GA.rhoMap A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
            (GA.gammaCompl A.lab (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) =
      adjoinNewEdgeAct A S I J γ (extendBoundary A S g I J e (p,v)) :=
  Subtype.ext (extendDeformation_equivariant A S g I J e p.val v γ)

/-- (4.2.13) on the atlas boundary. -/
def adjoinEdge (K : KSet X) :
    HA.tensorCx ((boundaryK (A.restrict S g) R I J).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶
      (boundaryK A R (GA.upSet S I) (GA.upSet S J)).obj K :=
  DeformationProduct.productMap R A.lab S (boundarySupport (A.restrict S g) I J K)ᶜ
    (adjoinOldEdgeAct A S g I J) (adjoinOldEdgeAct_mapsTo A S g I J K)
    (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewEdgeAct A S I J) (adjoinNewEdgeAct_mapsTo A S I J K)
    (extendBoundary A S g I J e) (extendBoundary_mapsTo A S g I J e K)
    (extendBoundary_equivariant A S g I J e)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)

theorem adjoinEdge_res (K L : KSet X) (u : L.1 ⊆ K.1) :
    HA.tensorMap ((boundaryK (A.restrict S g) R I J).res K L u)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinEdge A R S g I J e L = adjoinEdge A R S g I J e K ≫
      (boundaryK A R (GA.upSet S I) (GA.upSet S J)).res K L u := by
  have h := DeformationProduct.productMap_natural R A.lab S
    (boundarySupport (A.restrict S g) I J K)ᶜ
    (adjoinOldEdgeAct A S g I J) (adjoinOldEdgeAct_mapsTo A S g I J K)
    (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewEdgeAct A S I J) (adjoinNewEdgeAct_mapsTo A S I J K)
    (extendBoundary A S g I J e) (extendBoundary_mapsTo A S g I J e K)
    (extendBoundary_equivariant A S g I J e)
    (boundarySupport (A.restrict S g) I J L)ᶜ
    (adjoinOldEdgeAct A S g I J) (adjoinOldEdgeAct_mapsTo A S g I J L)
    (boundarySupport A (GA.upSet S I) (GA.upSet S J) L)ᶜ
    (adjoinNewEdgeAct A S I J) (adjoinNewEdgeAct_mapsTo A S I J L)
    (extendBoundary A S g I J e) (extendBoundary_mapsTo A S g I J e L)
    (extendBoundary_equivariant A S g I J e)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)
    (ContinuousMap.id _)
    (fun _ hp hx => hp (supp_mono (A.restrict S g) I J K L u hx))
    (ContinuousMap.id _)
    (fun _ hp hx => hp (supp_mono A (GA.upSet S I) (GA.upSet S J) K L u hx))
    (fun _ _ => rfl)
    (boundaryRestrict (A.restrict S g) R I J K L u)
    (boundaryRestrict A R (GA.upSet S I) (GA.upSet S J) K L u)
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [CategoryTheory.Functor.map_id] at h
  exact h.symm

theorem adjoinEdge_transfer (K : KSet X) (I' J' : Finset ↥S) (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) :
    HA.tensorMap ((boundaryTransfer (A.restrict S g) R I J a b c).app K)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinEdge A R S g I' J' b K = adjoinEdge A R S g I J e K ≫
      (boundaryTransfer A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a)
        (GA.upSet_subset b) (GA.upSet_subset c)).app K := by
  have h := DeformationProduct.productMap_natural R A.lab S
    (boundarySupport (A.restrict S g) I J K)ᶜ
    (adjoinOldEdgeAct A S g I J) (adjoinOldEdgeAct_mapsTo A S g I J K)
    (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewEdgeAct A S I J) (adjoinNewEdgeAct_mapsTo A S I J K)
    (extendBoundary A S g I J e) (extendBoundary_mapsTo A S g I J e K)
    (extendBoundary_equivariant A S g I J e)
    (boundarySupport (A.restrict S g) I' J' K)ᶜ
    (adjoinOldEdgeAct A S g I' J') (adjoinOldEdgeAct_mapsTo A S g I' J' K)
    (boundarySupport A (GA.upSet S I') (GA.upSet S J') K)ᶜ
    (adjoinNewEdgeAct A S I' J') (adjoinNewEdgeAct_mapsTo A S I' J' K)
    (extendBoundary A S g I' J' b) (extendBoundary_mapsTo A S g I' J' b K)
    (extendBoundary_equivariant A S g I' J' b)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)
    (boundaryDeformMap (A.restrict S g) I J a b c)
    (fun p hp hx => hp ((deformMap_mem_supp_iff (A.restrict S g) I J a b c K p.val).mp hx))
    (boundaryDeformMap A (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a)
      (GA.upSet_subset b) (GA.upSet_subset c))
    (fun p hp hx => hp ((deformMap_mem_supp_iff A _ _ (GA.upSet_subset a) (GA.upSet_subset b)
      (GA.upSet_subset c) K p.val).mp hx))
    (fun p v => Subtype.ext (extendDeformation_natural A S g I J e p.val v a b c).symm)
    (boundaryChainTransfer (A.restrict S g) R I J a b c K)
    (boundaryChainTransfer A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a)
      (GA.upSet_subset b) (GA.upSet_subset c) K)
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [CategoryTheory.Functor.map_id] at h
  exact h.symm

/-- The products commute with the inclusion of the atlas boundary. -/
theorem adjoin_boundary (K : KSet X) :
    adjoinEdge A R S g I J e K ≫ (boundaryArrow A R (GA.upSet S I) (GA.upSet S J)).app K =
      HA.tensorMap ((boundaryArrow (A.restrict S g) R I J).app K)
          (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
        adjoinRel A R S g I J e K := by
  have h := DeformationProduct.productMap_natural R A.lab S
    (boundarySupport (A.restrict S g) I J K)ᶜ
    (adjoinOldEdgeAct A S g I J) (adjoinOldEdgeAct_mapsTo A S g I J K)
    (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewEdgeAct A S I J) (adjoinNewEdgeAct_mapsTo A S I J K)
    (extendBoundary A S g I J e) (extendBoundary_mapsTo A S g I J e K)
    (extendBoundary_equivariant A S g I J e)
    (supp (A.restrict S g) I J K)ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J K)
    (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J K)
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e K)
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g)
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hx => hx)
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hx => hx)
    (fun _ _ => rfl)
    (boundaryChainIncl (A.restrict S g) R I J K)
    (boundaryChainIncl A R (GA.upSet S I) (GA.upSet S J) K)
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

theorem adjoinRel_component (K : KSet X) :
    ∃ (hk : (d + (GA.dimE A.lab Finset.univ : ℤ)) =
        (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) +
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))
      (hf : Set.MapsTo (extendDeformation A S g I J e)
        (HA.relativeShuffleSet (supp (A.restrict S g) I J K)ᶜ
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
        (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ),
      ∀ (p q : ℕ) (x : (twistedChains (A.restrict S g) R I J K).X p)
        (y : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q),
      fixedVal R A.lab Finset.univ _
          (deformChainAct A R (GA.upSet S I) (GA.upSet S J) K) (p+q)
          ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
              (twistedChains A R (GA.upSet S I) (GA.upSet S J) K) (p+q)).hom
            ((adjoinRel A R S g I J e K).f
              ((d + (GA.dimE A.lab Finset.univ : ℤ)) - ((p+q : ℕ) : ℤ))
              (HA.tensorIn
                ((HA.regradeFunctor R
                  (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj
                    (twistedChains (A.restrict S g) R I J K))
                ((HA.regradeFunctor R
                  (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).obj
                    (vectorChains R A.lab
                      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
                ((d + (GA.dimE A.lab Finset.univ : ℤ)) - ((p+q : ℕ) : ℤ))
                ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) - (p:ℤ))
                ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q:ℤ))
                (by omega)
                (((HA.regradeIso R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
                    (twistedChains (A.restrict S g) R I J K) p).inv x) ⊗ₜ[R]
                  ((HA.regradeIso R
                    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
                    (vectorChains R A.lab
                      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q).inv y))))) =
        HA.shiftSign R ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) *
            ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q:ℤ))) •
          TensorProduct.map ((HA.pairMap R _ _ (extendDeformation A S g I J e) hf).f (p+q)).hom
            (LinearMap.id (M := Module.Dual R (GA.ObsLine A.lab Finset.univ R)))
            (adjoinRaw A.lab R S (supp (A.restrict S g) I J K)ᶜ p q
              (fixedVal R (A.restrict S g).lab Finset.univ _
                (deformChainAct (A.restrict S g) R I J K) p x)
              (fixedVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _
                (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
                q y)) := by
  refine ⟨adjoin_degree A S g, extendDeformation_mapsTo A S g I J e K, fun p q x y => ?_⟩
  exact DeformationProduct.productMap_component R A.lab S (supp (A.restrict S g) I J K)ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J K)
    (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J K)
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e K)
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g) p q x y

theorem adjoinEdge_component (K : KSet X) :
    ∃ (hk : (d + (GA.dimE A.lab Finset.univ : ℤ)) =
        (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) +
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))
      (hf : Set.MapsTo ((⟨fun z => ⟨extendDeformation A S g I J e (z.1.val,z.2), z.1.property⟩,
          by fun_prop⟩ : C(↥(boundaryPart (A.restrict S g) I J) ×
            GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι),
              ↥(boundaryPart A (GA.upSet S I) (GA.upSet S J)))))
        (HA.relativeShuffleSet (boundarySupport (A.restrict S g) I J K)ᶜ
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
        (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ),
      ∀ (p q : ℕ) (x : (boundaryChains (A.restrict S g) R I J K).X p)
        (y : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q),
      fixedVal R A.lab Finset.univ _
          (boundaryChainAct A R (GA.upSet S I) (GA.upSet S J) K) (p+q)
          ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
              (boundaryChains A R (GA.upSet S I) (GA.upSet S J) K) (p+q)).hom
            ((adjoinEdge A R S g I J e K).f
              ((d + (GA.dimE A.lab Finset.univ : ℤ)) - ((p+q : ℕ) : ℤ))
              (HA.tensorIn
                ((HA.regradeFunctor R
                  (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj
                    (boundaryChains (A.restrict S g) R I J K))
                ((HA.regradeFunctor R
                  (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).obj
                    (vectorChains R A.lab
                      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
                ((d + (GA.dimE A.lab Finset.univ : ℤ)) - ((p+q : ℕ) : ℤ))
                ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) - (p:ℤ))
                ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q:ℤ))
                (by omega)
                (((HA.regradeIso R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
                    (boundaryChains (A.restrict S g) R I J K) p).inv x) ⊗ₜ[R]
                  ((HA.regradeIso R
                    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
                    (vectorChains R A.lab
                      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q).inv y))))) =
        HA.shiftSign R ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) *
            ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q:ℤ))) •
          TensorProduct.map ((HA.pairMap R _ _ ((⟨fun z =>
              ⟨extendDeformation A S g I J e (z.1.val,z.2), z.1.property⟩, by fun_prop⟩ :
                C(↥(boundaryPart (A.restrict S g) I J) ×
                  GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι),
                    ↥(boundaryPart A (GA.upSet S I) (GA.upSet S J))))) hf).f (p+q)).hom
            (LinearMap.id (M := Module.Dual R (GA.ObsLine A.lab Finset.univ R)))
            (adjoinRaw A.lab R S (boundarySupport (A.restrict S g) I J K)ᶜ p q
              (fixedVal R (A.restrict S g).lab Finset.univ _
                (boundaryChainAct (A.restrict S g) R I J K) p x)
              (fixedVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _
                (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
                q y)) := by
  refine ⟨adjoin_degree A S g, extendBoundary_mapsTo A S g I J e K, fun p q x y => ?_⟩
  exact DeformationProduct.productMap_component R A.lab S
    (boundarySupport (A.restrict S g) I J K)ᶜ
    (adjoinOldEdgeAct A S g I J) (adjoinOldEdgeAct_mapsTo A S g I J K)
    (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewEdgeAct A S I J) (adjoinNewEdgeAct_mapsTo A S I J K)
    (extendBoundary A S g I J e) (extendBoundary_mapsTo A S g I J e K)
    (extendBoundary_equivariant A S g I J e)
    (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (adjoin_degree A S g) p q x y

end ImplicitAtlas.Full.VA
end

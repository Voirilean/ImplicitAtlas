import ImplicitAtlas.Impl.Full.VA.PartialExtension.Weight
import ImplicitAtlas.Impl.Full.VA.TensorBoundaryCone
import ImplicitAtlas.Specs.Full.VA.ExteriorDeformationProduct
import ImplicitAtlas.Specs.Full.VA.WeightedIntervals

/-!
Pardon, arXiv:1309.2370v6, (4.2.5)–(4.2.6), (4.2.8)–(4.2.10) and (4.2.13).

The enlargement maps of the partial virtual cochains.  The relative map is `adjoinRel`;
the absolute map `adjoinAbs` is the map of boundary cones built from `adjoinEdge` and
`adjoinRel`.  Both commute with restriction, with the inclusion of relative into absolute
cochains, and with the group-order weighted transfers, and their composites with a
transfer of the full atlas give (4.2.13) for a general target interval, compatibly with
shrinking either interval.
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

/-- (4.2.13) on absolute cochains: the map of the boundary cones. -/
def adjoinAbs (K : KSet X) :
    HA.tensorCx ((partialAbs (A.restrict S g) R I J).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶
      (partialAbs A R (GA.upSet S I) (GA.upSet S J)).obj K :=
  TensorBoundaryCone.adjoin ((boundaryArrow (A.restrict S g) R I J).app K)
    ((boundaryArrow A R (GA.upSet S I) (GA.upSet S J)).app K)
    (adjoinEdge A R S g I J e K) (adjoinRel A R S g I J e K) (adjoin_boundary A R S g I J e K)

/-- The formula on representatives of the cone. -/
theorem adjoinAbs_component (K : KSet X) (i j : ℤ)
    (x : ((boundaryK (A.restrict S g) R I J).obj K).X (i+1))
    (y : ((partialRel (A.restrict S g) R I J).obj K).X i)
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    (adjoinAbs A R S g I J e K).f (i+j)
        (HA.tensorIn ((partialAbs (A.restrict S g) R I J).obj K)
          (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (i+j) i j rfl
          ((x,y) ⊗ₜ[R] z)) =
      (((adjoinEdge A R S g I J e K).f (i+j+1)
          (HA.tensorIn ((boundaryK (A.restrict S g) R I J).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (i+j+1) (i+1) j (by omega) (x ⊗ₜ[R] z)),
        (adjoinRel A R S g I J e K).f (i+j)
          (HA.tensorIn ((partialRel (A.restrict S g) R I J).obj K)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (i+j) i j rfl (y ⊗ₜ[R] z))) :
        ↥(((boundaryK A R (GA.upSet S I) (GA.upSet S J)).obj K).X (i+j+1)) ×
          ↥(((partialRel A R (GA.upSet S I) (GA.upSet S J)).obj K).X (i+j))) :=
  TensorBoundaryCone.adjoin_in _ _ _ _ _ _ i j rfl x y z

/-- Compatibility with the inclusion of relative into absolute cochains. -/
theorem adjoin_incl (K : KSet X) :
    HA.tensorMap ((partialIncl (A.restrict S g) R I J).app K)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinAbs A R S g I J e K = adjoinRel A R S g I J e K ≫
      (partialIncl A R (GA.upSet S I) (GA.upSet S J)).app K :=
  TensorBoundaryCone.incl_adjoin _ _ _ _ _

/-- Compatibility with restriction of supports. -/
theorem adjoinAbs_res (K L : KSet X) (u : L.1 ⊆ K.1) :
    HA.tensorMap ((partialAbs (A.restrict S g) R I J).res K L u)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinAbs A R S g I J e L = adjoinAbs A R S g I J e K ≫
      (partialAbs A R (GA.upSet S I) (GA.upSet S J)).res K L u :=
  TensorBoundaryCone.adjoin_natural
    ((boundaryArrow (A.restrict S g) R I J).app K)
    ((boundaryArrow A R (GA.upSet S I) (GA.upSet S J)).app K)
    (adjoinEdge A R S g I J e K) (adjoinRel A R S g I J e K) (adjoin_boundary A R S g I J e K)
    ((boundaryArrow (A.restrict S g) R I J).app L)
    ((boundaryArrow A R (GA.upSet S I) (GA.upSet S J)).app L)
    (adjoinEdge A R S g I J e L) (adjoinRel A R S g I J e L) (adjoin_boundary A R S g I J e L)
    ((boundaryK (A.restrict S g) R I J).res K L u)
    ((partialRel (A.restrict S g) R I J).res K L u)
    ((boundaryK A R (GA.upSet S I) (GA.upSet S J)).res K L u)
    ((partialRel A R (GA.upSet S I) (GA.upSet S J)).res K L u)
    ((boundaryArrow (A.restrict S g) R I J).naturality K L u)
    ((boundaryArrow A R (GA.upSet S I) (GA.upSet S J)).naturality K L u)
    (adjoinEdge_res A R S g I J e K L u) (adjoinRel_res A R S g I J e K L u)

/-- The absolute maps commute with the unweighted transfers of (4.2.8). -/
theorem adjoinAbs_transfer (K : KSet X) (I' J' : Finset ↥S) (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) :
    HA.tensorMap ((absTransfer (A.restrict S g) R I J a b c).app K)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinAbs A R S g I' J' b K = adjoinAbs A R S g I J e K ≫
      (absTransfer A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a) (GA.upSet_subset b)
        (GA.upSet_subset c)).app K :=
  TensorBoundaryCone.adjoin_natural
    ((boundaryArrow (A.restrict S g) R I J).app K)
    ((boundaryArrow A R (GA.upSet S I) (GA.upSet S J)).app K)
    (adjoinEdge A R S g I J e K) (adjoinRel A R S g I J e K) (adjoin_boundary A R S g I J e K)
    ((boundaryArrow (A.restrict S g) R I' J').app K)
    ((boundaryArrow A R (GA.upSet S I') (GA.upSet S J')).app K)
    (adjoinEdge A R S g I' J' b K) (adjoinRel A R S g I' J' b K)
    (adjoin_boundary A R S g I' J' b K)
    ((boundaryTransfer (A.restrict S g) R I J a b c).app K)
    ((relTransfer (A.restrict S g) R I J a b c).app K)
    ((boundaryTransfer A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a)
      (GA.upSet_subset b) (GA.upSet_subset c)).app K)
    ((relTransfer A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a)
      (GA.upSet_subset b) (GA.upSet_subset c)).app K)
    (boundary_square (A.restrict S g) R I J a b c K)
    (boundary_square A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a)
      (GA.upSet_subset b) (GA.upSet_subset c) K)
    (adjoinEdge_transfer A R S g I J e K I' J' a b c)
    (adjoinRel_transfer A R S g I J e K I' J' a b c)

section Weighted

variable (h : GA.UnitsAt A.lab R)

include h in
/-- Convention 4.0.1 passes to the restricted atlas. -/
theorem adjoinUnits : GA.UnitsAt (A.restrict S g).lab R :=
  PartialExtension.units_restrict A.lab R S h

theorem adjoinWeight (J₁ J₂ : Finset ↥S) :
    transitionWeight (A.restrict S g).lab R (adjoinUnits A R S g h) J₁ J₂ =
      transitionWeight A.lab R h (GA.upSet S J₁) (GA.upSet S J₂) :=
  PartialExtension.weight_restrict A.lab R S h
    (PartialExtension.units_restrict A.lab R S h) J₁ J₂

/-- The relative maps commute with the weighted transfers (4.2.10). -/
theorem adjoinRel_weighted (K : KSet X) (I' J' : Finset ↥S) (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) :
    HA.tensorMap ((relDiagram (A.restrict S g) R (adjoinUnits A R S g h) K).map e b a c)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinRel A R S g I' J' b K = adjoinRel A R S g I J e K ≫
      (relDiagram A R h K).map (GA.upSet_subset e) (GA.upSet_subset b) (GA.upSet_subset a)
        (GA.upSet_subset c) := by
  rw [relDiagram_map, relDiagram_map, adjoinWeight A R S g h,
    PartialExtension.tensorMap_smul_left, Linear.smul_comp, Linear.comp_smul,
    adjoinRel_transfer]

/-- The absolute maps commute with the weighted transfers (4.2.9). -/
theorem adjoinAbs_weighted (K : KSet X) (I' J' : Finset ↥S) (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) :
    HA.tensorMap ((absDiagram (A.restrict S g) R (adjoinUnits A R S g h) K).map e b a c)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinAbs A R S g I' J' b K = adjoinAbs A R S g I J e K ≫
      (absDiagram A R h K).map (GA.upSet_subset e) (GA.upSet_subset b) (GA.upSet_subset a)
        (GA.upSet_subset c) := by
  rw [absDiagram_map, absDiagram_map, adjoinWeight A R S g h,
    PartialExtension.tensorMap_smul_left, Linear.smul_comp, Linear.comp_smul,
    adjoinAbs_transfer]

variable (I' J' : Finset ι) (hi : GA.upSet S I ⊆ I') (hm : I' ⊆ J') (hj : J' ⊆ GA.upSet S J)

/-- (4.2.13), relative, for a general target interval. -/
def adjoinRelTo (K : KSet X) :
    HA.tensorCx ((partialRel (A.restrict S g) R I J).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶
      (partialRel A R I' J').obj K :=
  adjoinRel A R S g I J e K ≫
    (relDiagram A R h K).map (GA.upSet_subset e) hm hi hj

/-- (4.2.13), absolute, for a general target interval. -/
def adjoinAbsTo (K : KSet X) :
    HA.tensorCx ((partialAbs (A.restrict S g) R I J).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶
      (partialAbs A R I' J').obj K :=
  adjoinAbs A R S g I J e K ≫
    (absDiagram A R h K).map (GA.upSet_subset e) hm hi hj

theorem adjoinTo_incl (K : KSet X) :
    HA.tensorMap ((partialIncl (A.restrict S g) R I J).app K)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinAbsTo A R S g I J e h I' J' hi hm hj K =
    adjoinRelTo A R S g I J e h I' J' hi hm hj K ≫ (partialIncl A R I' J').app K := by
  unfold adjoinAbsTo adjoinRelTo
  rw [← Category.assoc, adjoin_incl, Category.assoc, Category.assoc, weighted_incl_transfer]

theorem adjoinRelTo_res (K L : KSet X) (u : L.1 ⊆ K.1) :
    HA.tensorMap ((partialRel (A.restrict S g) R I J).res K L u)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinRelTo A R S g I J e h I' J' hi hm hj L =
    adjoinRelTo A R S g I J e h I' J' hi hm hj K ≫ (partialRel A R I' J').res K L u := by
  unfold adjoinRelTo
  rw [← Category.assoc, adjoinRel_res, Category.assoc, Category.assoc, relDiagram_map,
    relDiagram_map, Linear.comp_smul, Linear.smul_comp,
    (relTransfer A R (GA.upSet S I) (GA.upSet S J) hi hm hj).naturality]

theorem adjoinAbsTo_res (K L : KSet X) (u : L.1 ⊆ K.1) :
    HA.tensorMap ((partialAbs (A.restrict S g) R I J).res K L u)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinAbsTo A R S g I J e h I' J' hi hm hj L =
    adjoinAbsTo A R S g I J e h I' J' hi hm hj K ≫ (partialAbs A R I' J').res K L u := by
  unfold adjoinAbsTo
  rw [← Category.assoc, adjoinAbs_res, Category.assoc, Category.assoc, absDiagram_map,
    absDiagram_map, Linear.comp_smul, Linear.smul_comp,
    (absTransfer A R (GA.upSet S I) (GA.upSet S J) hi hm hj).naturality]

/-- The maps (4.2.13) followed by a further shrinking of the target interval. -/
theorem adjoinAbsTo_target (K : KSet X) (I'' J'' : Finset ι) (a : I' ⊆ I'') (b : I'' ⊆ J'')
    (c : J'' ⊆ J') :
    adjoinAbsTo A R S g I J e h I' J' hi hm hj K ≫ (absDiagram A R h K).map hm b a c =
      adjoinAbsTo A R S g I J e h I'' J'' (hi.trans a) b (c.trans hj) K := by
  unfold adjoinAbsTo
  rw [Category.assoc, (absDiagram A R h K).map_comp]

theorem adjoinRelTo_target (K : KSet X) (I'' J'' : Finset ι) (a : I' ⊆ I'') (b : I'' ⊆ J'')
    (c : J'' ⊆ J') :
    adjoinRelTo A R S g I J e h I' J' hi hm hj K ≫ (relDiagram A R h K).map hm b a c =
      adjoinRelTo A R S g I J e h I'' J'' (hi.trans a) b (c.trans hj) K := by
  unfold adjoinRelTo
  rw [Category.assoc, (relDiagram A R h K).map_comp]

/-- The maps (4.2.13) are compatible with shrinking the source interval, hence
pass to the homotopy colimit over intervals. -/
theorem adjoinAbsTo_source (K : KSet X) (I₁ J₁ : Finset ↥S) (a : I ⊆ I₁) (b : I₁ ⊆ J₁)
    (c : J₁ ⊆ J) (hi₁ : GA.upSet S I₁ ⊆ I') (hj₁ : J' ⊆ GA.upSet S J₁) :
    HA.tensorMap ((absDiagram (A.restrict S g) R (adjoinUnits A R S g h) K).map e b a c)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinAbsTo A R S g I₁ J₁ b h I' J' hi₁ hm hj₁ K =
    adjoinAbsTo A R S g I J e h I' J' hi hm hj K := by
  unfold adjoinAbsTo
  rw [← Category.assoc, adjoinAbs_weighted, Category.assoc, (absDiagram A R h K).map_comp]

theorem adjoinRelTo_source (K : KSet X) (I₁ J₁ : Finset ↥S) (a : I ⊆ I₁) (b : I₁ ⊆ J₁)
    (c : J₁ ⊆ J) (hi₁ : GA.upSet S I₁ ⊆ I') (hj₁ : J' ⊆ GA.upSet S J₁) :
    HA.tensorMap ((relDiagram (A.restrict S g) R (adjoinUnits A R S g h) K).map e b a c)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinRelTo A R S g I₁ J₁ b h I' J' hi₁ hm hj₁ K =
    adjoinRelTo A R S g I J e h I' J' hi hm hj K := by
  unfold adjoinRelTo
  rw [← Category.assoc, adjoinRel_weighted, Category.assoc, (relDiagram A R h K).map_comp]

end Weighted

end ImplicitAtlas.Full.VA
end

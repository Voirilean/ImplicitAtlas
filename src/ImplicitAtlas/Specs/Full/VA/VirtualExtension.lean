import ImplicitAtlas.Impl.Full.VA.VirtualExtension.Total
import ImplicitAtlas.Specs.Full.VA.PartialExtension
import ImplicitAtlas.Specs.Full.VA.VirtualPresheaves

/-!
Pardon, arXiv:1309.2370v6, (4.2.14).

The enlargement maps of the virtual cochain homotopy colimits.  The interval maps are
those of (4.2.13) (`adjoinRel`, `adjoinAbs`); the flag of intervals of the sub-atlas is
sent to the flag of `GA.upSet` intervals, and the obstruction factor stays on the right.
Only the group-order condition of the full atlas is needed.
-/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
  (u : GA.UnitsAt (A.restrict S g).lab R) (K : KSet X)

/-- `GA.upSet` as an order embedding of the interval posets. -/
def upEmbedding : Finset ↥S ↪o Finset ι :=
  OrderEmbedding.ofMapLEIff (GA.upSet S) fun _ _ => Finset.map_subset_map

omit [DecidableEq ι] [Fintype ι] in
theorem upEmbedding_apply (I : Finset ↥S) : upEmbedding S I = GA.upSet S I := rfl

/-- The strict flag of the full atlas underlying a strict flag of the sub-atlas. -/
def extendFlag {p : ℕ} (σ : HA.BarFlag (Finset ↥S) p) : HA.BarFlag (Finset ι) p :=
  VirtualExtension.mapFlag (upEmbedding S) σ

omit [DecidableEq ι] [Fintype ι] in
theorem extendFlag_apply {p : ℕ} (σ : HA.BarFlag (Finset ↥S) p) (k : Fin (p+1)) :
    extendFlag S σ k = GA.upSet S (σ k) := rfl

/-- (4.2.14) on relative virtual cochains. -/
def extendVirtualRel :
    HA.tensorCx ((virtualRel (A.restrict S g) R u).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶
      (virtualRel A R h).obj K :=
  VirtualExtension.extend (relDiagram (A.restrict S g) R u K) (relDiagram A R h K)
    (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (upEmbedding S)
    (fun I J e => adjoinRel A R S g I J e K)
    (fun I J I' J' e e' a b => adjoinRel_weighted A R S g I J e h K I' J' a e' b)

/-- (4.2.14) on absolute virtual cochains. -/
def extendVirtualAbs :
    HA.tensorCx ((virtualAbs (A.restrict S g) R u).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶
      (virtualAbs A R h).obj K :=
  VirtualExtension.extend (absDiagram (A.restrict S g) R u K) (absDiagram A R h K)
    (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (upEmbedding S)
    (fun I J e => adjoinAbs A R S g I J e K)
    (fun I J I' J' e e' a b => adjoinAbs_weighted A R S g I J e h K I' J' a e' b)

/-- The formula on every strict flag, relative case. -/
theorem extendVirtualRel_flag (n i j : ℤ) (hij : i + j = n) (p : ℕ)
    (σ : HA.BarFlag (Finset ↥S) p)
    (x : (HA.flagValue (relDiagram (A.restrict S g) R u K) σ).X (i + (p : ℤ)))
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    (extendVirtualRel A R h S g u K).f n
        (HA.tensorIn ((virtualRel (A.restrict S g) R u).obj K)
          (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) n i j hij
          (HA.flagSumIn (relDiagram (A.restrict S g) R u K) p i
            (HA.flagIn (relDiagram (A.restrict S g) R u K) p (i + (p : ℤ)) σ x) ⊗ₜ[R] z)) =
      HA.flagSumIn (relDiagram A R h K) p n
        (HA.flagIn (relDiagram A R h K) p (n + (p : ℤ)) (extendFlag S σ)
          ((adjoinRel A R S g (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) K).f
            (n + (p : ℤ))
            (HA.tensorIn ((partialRel (A.restrict S g) R (σ 0) (σ (Fin.last p))).obj K)
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (n + (p : ℤ)) (i + (p : ℤ)) j (by omega) (x ⊗ₜ[R] z)))) :=
  VirtualExtension.extend_flag _ _ _ _ _ _ n i j hij p σ x z

/-- The formula on every strict flag, absolute case. -/
theorem extendVirtualAbs_flag (n i j : ℤ) (hij : i + j = n) (p : ℕ)
    (σ : HA.BarFlag (Finset ↥S) p)
    (x : (HA.flagValue (absDiagram (A.restrict S g) R u K) σ).X (i + (p : ℤ)))
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    (extendVirtualAbs A R h S g u K).f n
        (HA.tensorIn ((virtualAbs (A.restrict S g) R u).obj K)
          (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) n i j hij
          (HA.flagSumIn (absDiagram (A.restrict S g) R u K) p i
            (HA.flagIn (absDiagram (A.restrict S g) R u K) p (i + (p : ℤ)) σ x) ⊗ₜ[R] z)) =
      HA.flagSumIn (absDiagram A R h K) p n
        (HA.flagIn (absDiagram A R h K) p (n + (p : ℤ)) (extendFlag S σ)
          ((adjoinAbs A R S g (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) K).f
            (n + (p : ℤ))
            (HA.tensorIn ((partialAbs (A.restrict S g) R (σ 0) (σ (Fin.last p))).obj K)
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (n + (p : ℤ)) (i + (p : ℤ)) j (by omega) (x ⊗ₜ[R] z)))) :=
  VirtualExtension.extend_flag _ _ _ _ _ _ n i j hij p σ x z

theorem extendVirtualRel_vertex (I : Finset ↥S) :
    HA.tensorMap (HA.vertexIncl (relDiagram (A.restrict S g) R u K) I)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      extendVirtualRel A R h S g u K =
      adjoinRel A R S g I I (Finset.Subset.refl I) K ≫
        HA.vertexIncl (relDiagram A R h K) (GA.upSet S I) :=
  VirtualExtension.extend_vertex _ _ _ _ _ _ I

theorem extendVirtualAbs_vertex (I : Finset ↥S) :
    HA.tensorMap (HA.vertexIncl (absDiagram (A.restrict S g) R u K) I)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      extendVirtualAbs A R h S g u K =
      adjoinAbs A R S g I I (Finset.Subset.refl I) K ≫
        HA.vertexIncl (absDiagram A R h K) (GA.upSet S I) :=
  VirtualExtension.extend_vertex _ _ _ _ _ _ I

/-- The relative and absolute maps commute with the inclusions (4.2.11). -/
theorem extendVirtual_incl :
    HA.tensorMap ((virtualIncl (A.restrict S g) R u).app K)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      extendVirtualAbs A R h S g u K =
      extendVirtualRel A R h S g u K ≫ (virtualIncl A R h).app K :=
  VirtualExtension.extend_natural _ _ _ _ _ _ _ _ _ _
    (inclDiagramHom (A.restrict S g) R u K) (inclDiagramHom A R h K)
    (fun I J e => adjoin_incl A R S g I J e K)

/-- Naturality under restriction of the compact support, relative case. -/
theorem extendVirtualRel_res (L : KSet X) (hKL : L.1 ⊆ K.1) :
    HA.tensorMap ((virtualRel (A.restrict S g) R u).res K L hKL)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      extendVirtualRel A R h S g u L =
      extendVirtualRel A R h S g u K ≫ (virtualRel A R h).res K L hKL :=
  VirtualExtension.extend_natural _ _ _ _ _ _ _ _ _ _
    (relDiagramRes (A.restrict S g) R u K L hKL) (relDiagramRes A R h K L hKL)
    (fun I J e => adjoinRel_res A R S g I J e K L hKL)

/-- Naturality under restriction of the compact support, absolute case. -/
theorem extendVirtualAbs_res (L : KSet X) (hKL : L.1 ⊆ K.1) :
    HA.tensorMap ((virtualAbs (A.restrict S g) R u).res K L hKL)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      extendVirtualAbs A R h S g u L =
      extendVirtualAbs A R h S g u K ≫ (virtualAbs A R h).res K L hKL :=
  VirtualExtension.extend_natural _ _ _ _ _ _ _ _ _ _
    (absDiagramRes (A.restrict S g) R u K L hKL) (absDiagramRes A R h K L hKL)
    (fun I J e => adjoinAbs_res A R S g I J e K L hKL)

end ImplicitAtlas.Full.VA
end

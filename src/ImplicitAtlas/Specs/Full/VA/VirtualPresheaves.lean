import ImplicitAtlas.Impl.Full.VA.VirtualPresheaves.Diagrams

/-! # Virtual cochain K-presheaves and relative-to-absolute inclusion
(Pardon v6 pp. 34–37, (4.2.9)–(4.2.11), Appendix A.7.2)

Constructs the homotopy colimit compact-set presheaves `virtualRel` (4.2.10)
and `virtualAbs` (4.2.9), together with the natural inclusion `virtualIncl` (4.2.11),
with definitional object equalities, per-strict-flag formulas, and vertex
compatibility with (4.2.6).
-/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- The relative virtual cochain K-presheaf (4.2.10):
`K ↦ hocolim (relDiagram A R h K)`. -/
def virtualRel : HA.KComplex R X where
  obj K := HA.totalDiagram (relDiagram A R h K)
  res K L hKL := HA.totalMap (relDiagramRes A R h K L hKL)
  res_id K := by
    dsimp only
    rw [relDiagramRes_id]
    exact HA.totalMap_id (relDiagram A R h K)
  res_comp K L M hKL hLM := by
    dsimp only
    rw [← HA.totalMap_comp, relDiagramRes_comp]

/-- The absolute virtual cochain K-presheaf (4.2.9):
`K ↦ hocolim (absDiagram A R h K)`. -/
def virtualAbs : HA.KComplex R X where
  obj K := HA.totalDiagram (absDiagram A R h K)
  res K L hKL := HA.totalMap (absDiagramRes A R h K L hKL)
  res_id K := by
    dsimp only
    rw [absDiagramRes_id]
    exact HA.totalMap_id (absDiagram A R h K)
  res_comp K L M hKL hLM := by
    dsimp only
    rw [← HA.totalMap_comp, absDiagramRes_comp]

/-- The canonical natural map (4.2.11) from relative to absolute virtual cochains,
induced by the intervalwise inclusion `partialIncl` (4.2.6). -/
def virtualIncl : HA.KArrow (virtualRel A R h) (virtualAbs A R h) where
  app K := HA.totalMap (inclDiagramHom A R h K)
  naturality K L hKL := by
    change HA.totalMap (relDiagramRes A R h K L hKL) ≫ HA.totalMap (inclDiagramHom A R h L) =
      HA.totalMap (inclDiagramHom A R h K) ≫ HA.totalMap (absDiagramRes A R h K L hKL)
    rw [← HA.totalMap_comp, ← HA.totalMap_comp, inclDiagramHom_naturality]

theorem virtualRel_obj (K : KSet X) :
    (virtualRel A R h).obj K = HA.totalDiagram (relDiagram A R h K) := rfl

theorem virtualAbs_obj (K : KSet X) :
    (virtualAbs A R h).obj K = HA.totalDiagram (absDiagram A R h K) := rfl

theorem virtualRel_res (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    (virtualRel A R h).res K L hKL = HA.totalMap (relDiagramRes A R h K L hKL) := rfl

theorem virtualAbs_res (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    (virtualAbs A R h).res K L hKL = HA.totalMap (absDiagramRes A R h K L hKL) := rfl

theorem virtualIncl_app (K : KSet X) :
    (virtualIncl A R h).app K = HA.totalMap (inclDiagramHom A R h K) := rfl

/-- Vertex compatibility of `virtualIncl` with (4.2.6) at each diagonal vertex `I`. -/
theorem virtualIncl_vertex (K : KSet X) (I : Finset ι) :
    HA.vertexIncl (relDiagram A R h K) I ≫ (virtualIncl A R h).app K =
      (partialIncl A R I I).app K ≫ HA.vertexIncl (absDiagram A R h K) I :=
  (HA.vertexIncl_naturality (inclDiagramHom A R h K) I).symm

/-- Vertex compatibility of `virtualRel` restriction with `partialRel` restriction. -/
theorem virtualRel_vertex_res (K L : KSet X) (hKL : L.1 ⊆ K.1) (I : Finset ι) :
    HA.vertexIncl (relDiagram A R h K) I ≫ (virtualRel A R h).res K L hKL =
      (partialRel A R I I).res K L hKL ≫ HA.vertexIncl (relDiagram A R h L) I :=
  (HA.vertexIncl_naturality (relDiagramRes A R h K L hKL) I).symm

/-- Vertex compatibility of `virtualAbs` restriction with `partialAbs` restriction. -/
theorem virtualAbs_vertex_res (K L : KSet X) (hKL : L.1 ⊆ K.1) (I : Finset ι) :
    HA.vertexIncl (absDiagram A R h K) I ≫ (virtualAbs A R h).res K L hKL =
      (partialAbs A R I I).res K L hKL ≫ HA.vertexIncl (absDiagram A R h L) I :=
  (HA.vertexIncl_naturality (absDiagramRes A R h K L hKL) I).symm

/-- Strict-flag formula for compact restriction on `virtualRel`. -/
theorem virtualRel_res_flag (K L : KSet X) (hKL : L.1 ⊆ K.1)
    (q : ℤ) (p : ℕ) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue (relDiagram A R h K) σ).X (q + (p : ℤ))) :
    ((virtualRel A R h).res K L hKL).f q
        (HA.flagSumIn (relDiagram A R h K) p q
          (HA.flagIn (relDiagram A R h K) p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn (relDiagram A R h L) p q
        (HA.flagIn (relDiagram A R h L) p (q + (p : ℤ)) σ
          (((partialRel A R (σ 0) (σ (Fin.last p))).res K L hKL).f (q + (p : ℤ)) x)) :=
  totalMap_flag (relDiagramRes A R h K L hKL) q p σ x

/-- Strict-flag formula for compact restriction on `virtualAbs`. -/
theorem virtualAbs_res_flag (K L : KSet X) (hKL : L.1 ⊆ K.1)
    (q : ℤ) (p : ℕ) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue (absDiagram A R h K) σ).X (q + (p : ℤ))) :
    ((virtualAbs A R h).res K L hKL).f q
        (HA.flagSumIn (absDiagram A R h K) p q
          (HA.flagIn (absDiagram A R h K) p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn (absDiagram A R h L) p q
        (HA.flagIn (absDiagram A R h L) p (q + (p : ℤ)) σ
          (((partialAbs A R (σ 0) (σ (Fin.last p))).res K L hKL).f (q + (p : ℤ)) x)) :=
  totalMap_flag (absDiagramRes A R h K L hKL) q p σ x

/-- Strict-flag formula for the relative-to-absolute inclusion `virtualIncl`. -/
theorem virtualIncl_app_flag (K : KSet X)
    (q : ℤ) (p : ℕ) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue (relDiagram A R h K) σ).X (q + (p : ℤ))) :
    ((virtualIncl A R h).app K).f q
        (HA.flagSumIn (relDiagram A R h K) p q
          (HA.flagIn (relDiagram A R h K) p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn (absDiagram A R h K) p q
        (HA.flagIn (absDiagram A R h K) p (q + (p : ℤ)) σ
          (((partialIncl A R (σ 0) (σ (Fin.last p))).app K).f (q + (p : ℤ)) x)) :=
  totalMap_flag (inclDiagramHom A R h K) q p σ x

end ImplicitAtlas.Full.VA
end

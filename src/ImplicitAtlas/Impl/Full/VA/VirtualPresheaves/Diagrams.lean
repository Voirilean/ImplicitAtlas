import ImplicitAtlas.Specs.Full.VA.WeightedIntervals

/-! # Diagram homomorphisms for virtual cochain presheaves (Pardon (4.2.9)–(4.2.11), A.7.2)

Lifts compact-set restriction maps and the relative-to-absolute inclusion (4.2.6)
to `HA.DiagramHom` on the normalized interval diagrams `relDiagram` and `absDiagram`,
and proves their identity, composition, naturality, and flag-level formulas.
-/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Diagrams
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- Compact restriction `K ⊇ L` on the normalized relative interval diagram (4.2.10). -/
def relDiagramRes (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    HA.DiagramHom (relDiagram A R h K) (relDiagram A R h L) where
  app I J _ := (partialRel A R I J).res K L hKL
  naturality {I J I' J'} e e' a b := by
    rw [relDiagram_map, relDiagram_map, Linear.smul_comp, Linear.comp_smul]
    exact congrArg (transitionWeight A.lab R h J J' • ·)
      ((relTransfer A R I J a e' b).naturality K L hKL).symm

/-- Compact restriction `K ⊇ L` on the normalized absolute interval diagram (4.2.9). -/
def absDiagramRes (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    HA.DiagramHom (absDiagram A R h K) (absDiagram A R h L) where
  app I J _ := (partialAbs A R I J).res K L hKL
  naturality {I J I' J'} e e' a b := by
    rw [absDiagram_map, absDiagram_map, Linear.smul_comp, Linear.comp_smul]
    exact congrArg (transitionWeight A.lab R h J J' • ·)
      ((absTransfer A R I J a e' b).naturality K L hKL).symm

/-- Relative-to-absolute inclusion (4.2.6) as a map of normalized interval diagrams. -/
def inclDiagramHom (K : KSet X) :
    HA.DiagramHom (relDiagram A R h K) (absDiagram A R h K) where
  app I J _ := (partialIncl A R I J).app K
  naturality {I J I' J'} e e' a b :=
    (weighted_incl_transfer A R h K I J I' J' e e' a b).symm

theorem relDiagramRes_id (K : KSet X) :
    relDiagramRes A R h K K (Set.Subset.refl K.1) = HA.DiagramHom.id (relDiagram A R h K) :=
  HA.DiagramHom.ext _ _ fun I J _ => (partialRel A R I J).res_id K

theorem relDiagramRes_comp (K L M : KSet X) (hKL : L.1 ⊆ K.1) (hLM : M.1 ⊆ L.1) :
    HA.DiagramHom.comp (relDiagramRes A R h K L hKL) (relDiagramRes A R h L M hLM) =
      relDiagramRes A R h K M (hLM.trans hKL) :=
  HA.DiagramHom.ext _ _ fun I J _ => (partialRel A R I J).res_comp K L M hKL hLM

theorem absDiagramRes_id (K : KSet X) :
    absDiagramRes A R h K K (Set.Subset.refl K.1) = HA.DiagramHom.id (absDiagram A R h K) :=
  HA.DiagramHom.ext _ _ fun I J _ => (partialAbs A R I J).res_id K

theorem absDiagramRes_comp (K L M : KSet X) (hKL : L.1 ⊆ K.1) (hLM : M.1 ⊆ L.1) :
    HA.DiagramHom.comp (absDiagramRes A R h K L hKL) (absDiagramRes A R h L M hLM) =
      absDiagramRes A R h K M (hLM.trans hKL) :=
  HA.DiagramHom.ext _ _ fun I J _ => (partialAbs A R I J).res_comp K L M hKL hLM

theorem inclDiagramHom_naturality (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    HA.DiagramHom.comp (relDiagramRes A R h K L hKL) (inclDiagramHom A R h L) =
      HA.DiagramHom.comp (inclDiagramHom A R h K) (absDiagramRes A R h K L hKL) :=
  HA.DiagramHom.ext _ _ fun I J _ => (partialIncl A R I J).naturality K L hKL

end Diagrams

section FlagFormula
variable {ι : Type} [Fintype ι] {R : Type} [CommRing R]

/-- Per-strict-flag action of `HA.totalMap` for any `HA.DiagramHom`. -/
theorem totalMap_flag {F G : HA.Diagram R (Finset ι)} (u : HA.DiagramHom F G)
    (q : ℤ) (p : ℕ) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue F σ).X (q + (p : ℤ))) :
    (HA.totalMap u).f q (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn G p q (HA.flagIn G p (q + (p : ℤ)) σ
        ((u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ)) x)) := by
  change HA.flagSumMap u q (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x)) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]

end FlagFormula

end ImplicitAtlas.Full.VA
end

import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Constructions

/-!
# Pairs of a boundary point and a time landing in an open set

The construction is stated over generic spaces so that no large object has to be unfolded.
-/

open TopologicalSpace
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

variable {V Y Z : Type} [TopologicalSpace V] [TopologicalSpace Y] [TopologicalSpace Z]
  (G : C(Y × unitInterval, Z)) (U : Opens (V × Z)) (N : Opens (V × Y))

theorem continuous_pairMap :
    Continuous fun q : ↥N × unitInterval => (q.1.1.1, G (q.1.1.2, q.2)) :=
  (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
    (G.continuous.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
      continuous_snd))

/-- The pairs of a point of `N` and a time whose image lies in `U`. -/
def pairD : Opens (↥N × unitInterval) :=
  ⟨(fun q : ↥N × unitInterval => (q.1.1.1, G (q.1.1.2, q.2))) ⁻¹' (U : Set (V × Z)),
    U.isOpen.preimage (continuous_pairMap G N)⟩

theorem mem_pairD (q : ↥N × unitInterval) :
    q ∈ pairD G U N ↔ (q.1.1.1, G (q.1.1.2, q.2)) ∈ U := Iff.rfl

theorem continuous_pairg :
    Continuous fun q : ↥(pairD G U N) =>
      (⟨(q.1.1.1.1, G (q.1.1.1.2, q.1.2)), q.2⟩ : ↥U) :=
  Continuous.subtype_mk ((continuous_pairMap G N).comp continuous_subtype_val) _

/-- The image point of such a pair. -/
def pairg : C(↥(pairD G U N), ↥U) :=
  ⟨fun q => ⟨(q.1.1.1.1, G (q.1.1.1.2, q.1.2)), q.2⟩, continuous_pairg G U N⟩

theorem pairg_fst (q : ↥(pairD G U N)) : (pairg G U N q).1.1 = q.1.1.1.1 := rfl

theorem pairg_snd (q : ↥(pairD G U N)) : (pairg G U N q).1.2 = G (q.1.1.1.2, q.1.2) := rfl

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end

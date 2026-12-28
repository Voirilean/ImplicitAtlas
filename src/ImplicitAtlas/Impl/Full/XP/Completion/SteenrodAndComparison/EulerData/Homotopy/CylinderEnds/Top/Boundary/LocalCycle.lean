import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary.LocalCycle.Naturality
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary

variable (R : Type) [CommRing R]

variable {M : Type} [TopologicalSpace M] [T2Space M] {B : Set M}

/-- The class of a boundary cycle at a point of `V` is represented by a chain of `V`. -/
theorem exists_local_cycle (V : Set ↥B) (hV : IsOpen V) (x : ↥V) (m : ℕ)
    (a : singularChain R ↥B m) :
    ∃ aV : singularChain R ↥V m,
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x}ᶜ : Set ↥V) m aV ∧
      (ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x.1}ᶜ : Set ↥B) m a →
        cl R ({x.1}ᶜ : Set ↥B) m (push R m (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, ↥B)) aV) =
          cl R ({x.1}ᶜ : Set ↥B) m a) := by
  let ι : C(↥V, ↥B) := ⟨Subtype.val, continuous_subtype_val⟩
  have hm : Set.MapsTo ι {x}ᶜ {x.1}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured ι Subtype.val_injective x x.1 rfl
  have hbij := HA.Impl.LocalCross.pointMap_bijective R ι hV.isOpenEmbedding_subtypeVal
    x x.1 rfl m hm
  obtain ⟨α, hα⟩ := hbij.2 (show HA.pointH R x.1 m from cl R ({x.1}ᶜ : Set ↥B) m a)
  obtain ⟨z, hz⟩ := HA.LocalProduct.class_surjective (singularPair R ({x}ᶜ : Set ↥V)) m α
  obtain ⟨aV, haV⟩ := pr_surj (R := R) ({x}ᶜ : Set ↥V) m
    ((singularPair R ({x}ᶜ : Set ↥V)).iCycles m z)
  have hrel : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x}ᶜ : Set ↥V) m aV := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [haV]
    exact HA.LocalProduct.cycle_d _ _ _ z
  have hclaV : cl R ({x}ᶜ : Set ↥V) m aV = α := by
    rw [cl_of hrel, chainClass_eq _ _ _ _ z haV.symm]
    exact hz
  refine ⟨aV, hrel, fun _ => ?_⟩
  rw [(localCycle_cl_push R ι hm m aV hrel).2, hclaV]
  exact hα

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary

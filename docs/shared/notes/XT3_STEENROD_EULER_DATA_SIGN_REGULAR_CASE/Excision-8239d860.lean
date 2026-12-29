import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkVanishing.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

section Excision
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish
  (excision)
variable {X R : Type} [TopologicalSpace X] [MetrizableSpace X] [CommRing R]

/-- Excision in the direction needed to construct a supported class on an ambient
neighbourhood from one defined close to the zero set. Use dimension shifting with
the same Godement sequence as in the local Thom class construction. -/
theorem excision_surj (A W : Opens X) (hcov : ∀ x, x ∈ A ∨ x ∈ W) (p : ℕ) :
    ∀ F : HA.OpenModule R X, HA.OpenSheafCondition F → Function.Surjective (rg F A p W) := by
  haveI : MetrizableSpace ↥W := Topology.IsEmbedding.subtypeVal.metrizableSpace
  induction p with
  | zero =>
    intro F hF x
    obtain ⟨σ, rfl⟩ := gam_surj A W hF x
    have eq : gres F A (inf_le_left : W ⊓ A ≤ W) σ =
        gres F A (inf_le_right : W ⊓ A ≤ A) 0 := by
      rw [map_zero]
      exact Subtype.ext σ.2
    obtain ⟨s, hs, -⟩ := gam_glue2 hF A W A σ 0 eq
    have h : (⊤ : Opens X) ≤ W ⊔ A := fun x _ => (hcov x).symm
    refine ⟨h0 (gres F A h s), ?_⟩
    rw [rg_h0, gres_gres]
    exact congrArg (gam F A W) hs
  | succ p ih =>
    intro F hF x
    let S := godement F hF
    obtain ⟨z, hz⟩ := (S.res W).conn_surj (A := preOpen (opensVal W) A) x
    obtain ⟨w, hw⟩ := ih S.Q S.shQ z
    obtain ⟨y, hy⟩ := S.conn_total (A := A) w
    refine ⟨y, ?_⟩
    have h := conn_rg S W hy
    rw [hw] at h
    exact (S.res W).conn_unique h hz

def excision_equiv (A W : Opens X) (hcov : ∀ x, x ∈ A ∨ x ∈ W) (p : ℕ)
    (F : HA.OpenModule R X) (hF : HA.OpenSheafCondition F) :
    RelCechH F A p ≃ₗ[R] HW F A p W :=
  LinearEquiv.ofBijective (rg F A p W) ⟨by
    intro a b he
    apply sub_eq_zero.mp
    exact excision A W hcov p F hF (a-b) (by rw [map_sub, he, sub_self]),
    excision_surj A W hcov p F hF⟩

end Excision

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end


import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderChart.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlue.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free

/-!
# Pardon §5.3.1 for the cylinder `B × [0,1]`: canonical orientation of the cylinder atlas

The covering groups of `boundaryAtlas S φ hv` are trivial, so the atlas is locally orientable
and every group order is invertible. By `OrientationExistence.orientationExists`, a compatible
orientation datum `(O, e)` exists. By `CylinderChart.proved`, the canonical interior chart-level
frames exist at every interior regular point; by `CylinderGlue.proved`, they glue into a global
continuous fibre comparison `θ` satisfying `IsCylStalkComparison` and `IsCylInteriorFrame`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderFrame

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- **Pardon §5.3.1 (5.3.3)**: canonical orientation of the cylinder section atlas. -/
theorem proved :
  ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s s' : VFC.Sec n r E)
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    IsCylCollar S s s' →
  ∀ (ι : Type) [DecidableEq ι]
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid
      ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r)),
    CylinderOrientationStatement R S φ hv := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' S hcol ι _ φ _ hv l
  let A := boundaryAtlas S φ hv
  have hΓ : ∀ I : Finset ι, Subsingleton (GA.Gamma A.lab I) := fun I =>
    (inferInstance : Subsingleton (∀ _ : ↥I, Unit))
  have hlo : GA.LocallyOrientable A :=
    GA.locallyOrientableOver_of_subsingleton A ℤ hΓ
  have hu : GA.UnitsAt A.lab R := fun a => by
    have h1 : @Fintype.card (A.lab.Γ a) (A.lab.finiteGroup a) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨(() : Unit), fun y => Subsingleton.elim (α := Unit) y ()⟩
    rw [h1, Nat.cast_one]
    exact isUnit_one
  obtain ⟨O, e, he⟩ := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
    ι ↥(famZeros S) ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) A R hu hlo
  have hK := fun (I : Finset ι) (x : ↥(famZeros S)) (y : A.Regular I)
      (p : GA.Foot A.transitions ∅ I y.val (A.base x))
      (hy : y.val ∉ A.charts.bd I) =>
    (@CylinderChart.proved R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ S ι _ φ _ hv l I x y p hy).exists
  obtain ⟨θ, hθ, hframe⟩ := @CylinderGlue.proved R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' S hcol
    ι _ φ _ hv l O e he
    (fun I x y p hy => (hK I x y p hy).choose)
    (fun I x y p hy => (hK I x y p hy).choose_spec)
  exact ⟨O, θ, e, hθ, hframe, he⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderFrame

end

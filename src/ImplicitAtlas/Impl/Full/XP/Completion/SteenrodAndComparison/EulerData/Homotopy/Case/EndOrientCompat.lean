import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackCompat

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

section PushFrames

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
  {R : Type} [CommRing R] {O₁ O₂ : GA.OrientationSystem X R}
theorem pushFrames_compatible (e₁ : GA.OrientationIdentification A R O₁)
    (he₁ : GA.CompatibleIdentification A R O₁ e₁)
    (τ : ∀ x : X, O₁.fiber x ≃ₗ[R] O₂.fiber x)
    (φ : O₁.openModule.Hom O₂.openModule) (φ_inv : O₂.openModule.Hom O₁.openModule)
    (hφ : ∀ (U : Opens X) (a : O₁.openModule.obj U) (x : X) (hx : x ∈ U),
      HA.openGerm O₂.openModule U x hx ((φ.app (op U)).hom a) =
        τ x (HA.openGerm O₁.openModule U x hx a))
    (hφ_inv : ∀ (U : Opens X) (a : O₂.openModule.obj U) (x : X) (hx : x ∈ U),
      HA.openGerm O₁.openModule U x hx ((φ_inv.app (op U)).hom a) =
        (τ x).symm (HA.openGerm O₂.openModule U x hx a)) :
    GA.CompatibleIdentification A R O₂ (pushFrames A e₁ τ) := by
  refine ⟨?_, ?_, ?_⟩
  · -- SheafIdentification
    intro I S hS
    obtain ⟨hfwd, hbwd⟩ := he₁.1 I S hS
    refine ⟨?_, ?_⟩
    · intro s hs
      have hs₁ : GA.IsPulledBackSection O₁ (fun z : S => z.1.base)
          (fun z => (τ z.1.base).symm (s z)) := by
        intro z0
        obtain ⟨W, hz0W, V, hV, a, ha⟩ := hs z0
        refine ⟨W, hz0W, V, hV, (φ_inv.app (op V)).hom a, fun u => ?_⟩
        dsimp only
        rw [ha u, hφ_inv V a u.val.1.base (hV u)]
      exact hfwd _ hs₁
    · intro t ht
      have hs₁ := hbwd t ht
      intro z0
      obtain ⟨W, hz0W, V, hV, a, ha⟩ := hs₁ z0
      refine ⟨W, hz0W, V, hV, (φ.app (op V)).hom a, fun u => ?_⟩
      change τ u.val.1.base ((e₁ I u.val.1.base u.val.1.chart u.val.1.foot).symm (t u.val)) = _
      have hau : (e₁ I u.val.1.base u.val.1.chart u.val.1.foot).symm (t u.val) =
          HA.openGerm O₁.openModule V u.val.1.base (hV u) a := ha u
      rw [hau, hφ V a u.val.1.base (hV u)]
  · -- EquivariantIdentification
    refine ⟨?_, ?_⟩
    · intro I x y p g p' v w
      exact he₁.2.1.1 I x y p g p' ((τ x).symm v) w
    · intro I x y p g hstab v w
      exact he₁.2.1.2 I x y p g hstab ((τ x).symm v) w
  · -- NormalCompatible
    obtain ⟨u, h1, h2, h3, h4, h5, hcompat⟩ := he₁.2.2
    exact ⟨u, h1, h2, h3, h4, h5, fun I J h y z x pI pJI c v =>
      hcompat I J h y z x pI pJI c ((τ x).symm v)⟩

theorem castFrames_compatible {lab : GA.Labels.{0,0} ι} {P : GA.PreAtlas X lab} {d d' : ℤ}
    (hd : d = d') (hP : P.Valid d) (hP' : P.Valid d') (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification (GA.Atlas.ofPre P hP) R O)
    (he : GA.CompatibleIdentification (GA.Atlas.ofPre P hP) R O e) :
    GA.CompatibleIdentification (GA.Atlas.ofPre P hP') R O (castFrames hd hP hP' O e) := by
  subst hd
  exact he

end PushFrames


end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end

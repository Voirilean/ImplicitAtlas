import ImplicitAtlas.Specs.Full.SA.CylinderOrientation

/-!
# The relative cycle of the germs of a local section near a chart point

For a compatible orientation identification, the values of the germs of one local section of the
orientation system are represented by a single relative cycle near a point of the regular chart.
-/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA
open scoped TensorProduct
noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom

theorem boundary_germ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (hCompat : GA.CompatibleIdentification A R O e) (I : Finset ι) (U : Opens X)
    (a : O.openModule.obj U) (x : X) (hx : x ∈ U) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (w : GA.ObsLine A.lab I R) :
    ∃ (K : KSet (A.Regular I)), y ∈ interior K.1 ∧
      ∃ c : GA.ReliefCycle A I R K,
        ∀ (z : GA.RegularZero A I) (hz : z.base ∈ U) (hzK : z.chart ∈ K.1),
          c.Represents z.chart hzK (e I z.base z.chart z.foot
            (HA.openGerm O.openModule U z.base hz a) w) := by
  have hS : IsOpen {z : GA.RegularZero A I | z.base ∈ U} :=
    U.isOpen.preimage (GA.RegularZero.pr₁ A I).continuous
  have hsec := GA.isPulledBackSection_germ O (fun z : GA.RegularZero A I => z.base) U a
  have hregS := (hCompat.1 I _ hS).1 _ hsec
  have hz₀mem : (⟨x, y, p⟩ : GA.RegularZero A I) ∈ {z : GA.RegularZero A I | z.base ∈ U} := hx
  obtain ⟨K, hyK, hK⟩ := hregS ⟨_, hz₀mem⟩
  obtain ⟨c, hc⟩ := hK w
  exact ⟨K, hyK, c, fun z hz hzK => hc ⟨z, hz⟩ hzK⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom
end

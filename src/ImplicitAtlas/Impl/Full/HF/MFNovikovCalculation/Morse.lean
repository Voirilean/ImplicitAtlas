import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Semilinear

noncomputable section
open scoped Classical TensorProduct
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {X : Type} [TopologicalSpace X] (D : DiskChain) (x : X)
  (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ)
  (capIso : capChangeGroup X ≃+ sphereGroup D x)
  {I : Type} [Fintype I] {ind : I → ℤ} (T : MC.RigidTrajectoryData I ind)
  (C : DgModule.{0,0} (hfCapRing D x c a capIso) (hfCapGraded D x c a capIso))
  (W : HF08MorseVertexCoordinates D x c a capIso T C)

local instance : RingHomInvPair (hfCapRingIso D x c a capIso).symm.toRingHom
    (hfCapRingIso D x c a capIso).toRingHom :=
  RingHomInvPair.of_ringEquiv (hfCapRingIso D x c a capIso).symm
local instance : RingHomInvPair (hfCapRingIso D x c a capIso).toRingHom
    (hfCapRingIso D x c a capIso).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (hfCapRingIso D x c a capIso)

def hfMorseHomologyIso :
    HF08VertexHomology C ≃ₛₗ[(hfCapRingIso D x c a capIso).symm.toRingHom]
      HNov T (HF08SphereGrading D x c a) :=
  hfSemilinearHomologyIso (hfCapRingIso D x c a capIso).symm C _ W.coordinates W.differential

theorem hfMorseHomologyIso_degree (n : ℤ) (z : HF08VertexHomology C) :
    z ∈ hfHomologyPiece C n ↔
      ClassDegree T (HF08SphereGrading D x c a) n
        (hfMorseHomologyIso D x c a capIso T C W z) := by
  let φ := (hfCapRingIso D x c a capIso).symm
  let d := up T (HF08Novikov D x c a)
  let e := W.coordinates
  let he := W.differential
  let q := hfMorseHomologyIso D x c a capIso T C W
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨hfCycleForward φ C d e he u, (W.degree _ _).mp hu, rfl⟩
  · rintro ⟨v,hv,hz⟩
    refine ⟨hfCycleBackward φ C d e he v, ?_, ?_⟩
    · apply (W.degree _ _).mpr
      change Homogeneous (HF08SphereGrading D x c a) ind n (e (e.symm v.val))
      simpa using hv
    · change q.symm ((boundaries T (HF08SphereGrading D x c a)).mkQ v) = z
      change (boundaries T (HF08SphereGrading D x c a)).mkQ v = q z at hz
      rw [hz, q.symm_apply_apply]

/-- The only topological input here is the MC04 base-change and rank result
for the actual signed complex; the Floer quotient comparison itself follows
from the chain coordinates, not from a homology-isomorphism premise. -/
theorem hfMorseComparison_of_baseChange (W : HF08MorseVertexCoordinates D x c a capIso T C) (N : ℕ)
    (base : BaseChange T (HF08SphereGrading D x c a) X N)
    (rank : RankFormula T (HF08SphereGrading D x c a) X N) :
    HF08MorseComparisonStatement D x c a capIso T C N := by
  exact ⟨hfMorseHomologyIso D x c a capIso T C W,
    hfMorseHomologyIso_degree D x c a capIso T C W, base.2.choose,
    base.2.choose_spec, rank⟩

end ImplicitAtlas.Full.HF
end

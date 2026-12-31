import ImplicitAtlas.Specs.Full.GW.SmoothOrientStages

/-! Finite observations in a fixed chart, for the smooth-domain comparison
in Pardon §B.13. The observations belong to points of the regular locus,
independently of the chart used to evaluate them. -/

noncomputable section
open Set Filter Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Full.GW.SmoothOrient

/-- A set-valued observation has a finite differentiable presentation at
the centre. Repetitions are allowed, and no ordering away from the centre
is part of the observation. -/
def Branches {Z : Type*} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Z → Set E) (d : E → Z) (x : E) : Prop :=
  ∃ (k : ℕ) (F : Fin k → E → E),
    (∀ i, F i x = 0 ∧ DifferentiableAt ℝ (F i) x) ∧
    ∀ᶠ v in 𝓝 x, S (d v) = range (fun i => F i v)

/-- Given two witness charts at the same point, the first provides a
class-dependent observation that can be evaluated by finitely many
differentiable branches in each of the two charts. -/
def Readouts : Prop :=
  Statement (fun data β D => AtRegular data β D (fun A m τR =>
    letI := τR
    ∀ (e d : PartialHomeomorph ↥(locus _ β (FinFam data A)) (Par m))
      (z : ↥(locus _ β (FinFam data A))), SmoothAt e z → SmoothAt d z →
      ∃ S : ↥(locus _ β (FinFam data A)) → Set (Par m),
        (∀ᶠ v in 𝓝 (e z), v - e z ∈ S (e.symm v)) ∧
        Branches S e.symm (e z) ∧ Branches S d.symm (d z)))

end ImplicitAtlas.Full.GW.SmoothOrient

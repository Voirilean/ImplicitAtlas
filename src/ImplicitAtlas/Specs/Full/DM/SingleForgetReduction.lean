import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW

/-- The unique normalization preimage of the last legal mark. -/
def lastLift {g n : ℕ} (A : StableMarked g (n+1)) : A.val.curve.N :=
  Classical.choose (A.val.curve.ν_surjective (A.val.mark (Fin.last n)))

theorem lastLift_ν {g n : ℕ} (A : StableMarked g (n+1)) :
    A.val.curve.ν (lastLift A) = A.val.mark (Fin.last n) :=
  Classical.choose_spec (A.val.curve.ν_surjective (A.val.mark (Fin.last n)))

/-- The connected normalization component containing the forgotten mark. -/
def lastBranch {g n : ℕ} (A : StableMarked g (n+1)) : Set A.val.curve.N :=
  connectedComponent (lastLift A)

/-- The exact quotient and surviving-normalization data of an elementary contraction
of the specified branch. This is the elimination data already present in ContractsOne,
with the collapsed set made explicit. -/
def ElementaryCollapse {g n : ℕ} (A B : MarkedCurve g n)
    (p : A.curve.C → B.curve.C) (E : Set A.curve.N) : Prop :=
  (∀ x y, p x = p y ↔ x = y ∨ (x ∈ A.curve.ν '' E ∧ y ∈ A.curve.ν '' E)) ∧
  ∃ (f : A.curve.N → B.curve.N) (j : B.curve.N → A.curve.N),
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f Eᶜ ∧
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j ∧
    (∀ y, j y ∈ Eᶜ ∧ f (j y) = y) ∧
    (∀ x ∈ Eᶜ, j (f x) = x ∧ B.curve.ν (f x) = p (A.curve.ν x))

/-- The single-forgetting contraction classification: if the dropped curve is stable,
only the final isomorphism occurs; otherwise the only component to collapse is the
one containing the forgotten mark, and the contraction records the actual survivor. -/
def SingleForgetReduction : Prop :=
  ∀ (g n : ℕ) (hg : stableRange g n) (A : StableMarked g (n+1))
    (s : Stabilization (n := n) (r := 1) A.val),
    (IsStable (markedRelation g n) (dropAux A.val) →
      ∃ e : MarkedCurve.Iso (dropAux A.val) s.target.val, ∀ x, e.hom x = s.contract x) ∧
    (¬ IsStable (markedRelation g n) (dropAux A.val) →
      ElementaryCollapse (dropAux A.val) s.target.val s.contract (lastBranch A))

end ImplicitAtlas.Full.DM

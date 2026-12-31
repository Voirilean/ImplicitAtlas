import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-!
Pardon Appendix B.7 (Lemmas B.7.2–B.7.6, Proposition B.7.7) decomposition of
`ImplicitAtlas.Full.GW.AtlasFamily.TwoPaths`.

The four child obligations are completely independent:
1. `BackBound`: uniform operator norm bound for `w.back p` near `p = 0`.
2. `ForwardBound`: uniform operator norm bound for `w.forward p` near `p = 0`.
3. `CoreDefectLimit`: core-disk piece norm limit of the composite defect
   `((w.f p).D ∘ w.forward p ∘ A ∘ w.back p - 1) η` (assuming the lifted bound on `back`/`forward`).
4. `NeckDefectLimit`: neck/end-cylinder piece norm limit of the composite defect
   `((w.f p).D ∘ w.forward p ∘ A ∘ w.back p - 1) η` (assuming the lifted bound on `back`/`forward`).

Preservation of evaluation functionals `σ.L p (w.forward p ξ) = σ.L 0 ξ` is proved directly
in the parent reduction from `σ.Good` and `w.Insert p false`.
-/

noncomputable section

open scoped Topology
open Filter
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Full.GW.AtlasFamilyTwoPaths

/-- Uniform operator-norm bound for the backward one-form transport `w.back p` near `p = 0`
(Pardon Lemma B.7.3). -/
def BackBound : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ‖w.back p‖ ≤ C

/-- Uniform operator-norm bound for the forward vector-field transport `w.forward p` near `p = 0`
(Pardon Lemma B.7.5). -/
def ForwardBound : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ‖w.forward p‖ ≤ C

/-- Core-disk contribution to the composite defect `((w.f p).D ∘ w.forward p ∘ A ∘ w.back p - 1) η`
vanishes uniformly in operator norm as `p → 0` (Pardon B.7.7, compact core part).
The uniform bound on `w.back` and `w.forward` is taken as a lifted hypothesis so this child is
independent of `BackBound` and `ForwardBound`. -/
def CoreDefectLimit : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ‖w.back p‖ ≤ C ∧ ‖w.forward p‖ ≤ C) →
    ∀ A : (w.f 0).H →L[ℝ] (w.f 0).X,
      AN.normalizedInverse (w.f 0).D A (σ.L 0) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (η : (w.f p).H) (a : Fin g.c.m → ℝ),
          (∀ i, CompactSq (g.D.k - 1)
            (g.coreForm p (w.form p ((w.f p).D (w.forward p (A (w.back p η))) - η)) i) (a i)) →
          ∑ i, a i ≤ ε * ‖η‖ ^ 2

/-- Neck/end-cylinder contribution to the composite defect
`((w.f p).D ∘ w.forward p ∘ A ∘ w.back p - 1) η` vanishes uniformly in operator norm as `p → 0`
(Pardon B.7.7, neck/end part via Lemmas B.7.2, B.7.4, B.7.6).
The uniform bound on `w.back` and `w.forward` is taken as a lifted hypothesis so this child is
independent of `BackBound` and `ForwardBound`. -/
def NeckDefectLimit : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ‖w.back p‖ ≤ C ∧ ‖w.forward p‖ ≤ C) →
    ∀ A : (w.f 0).H →L[ℝ] (w.f 0).X,
      AN.normalizedInverse (w.f 0).D A (σ.L 0) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (η : (w.f p).H) (b : Fin g.D.N → ℝ),
          (∀ j, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
            (g.neckForm p (w.form p ((w.f p).D (w.forward p (A (w.back p η))) - η)) j) 0 (b j)) →
          ∑ j, b j ≤ ε * ‖η‖ ^ 2

end ImplicitAtlas.Full.GW.AtlasFamilyTwoPaths

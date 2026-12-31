import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-! The two analytic inputs of `AtlasFamily.Decode`: regularity of small zeros of the chart
operator, and convergence of their tuples to the central one. -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.AtlasFamilyDecode
open AN EL DM AtlasFamily

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Small zeros of the chart operator are smooth solutions of the full equation,
node preimages included. -/
def Regular : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      ξ ∈ w.dom p → (w.f p).F ξ = 0 →
        letI := I.J.ac.manifold
        (g.D.norm p).IsSmooth 𝓘(ℝ,I.V) (w.tuple p ξ).map ∧
          ∀ hx, (w.tuple p ξ).Equation g.D.S.input hx

/-- Small zeros converge to the centre tuple: base, graph, marked points and
parameter, with no restriction on the smoothing pattern. -/
def Converge : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ N ∈ 𝓝 g.D.S.center, ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X,
      ‖ξ‖ ≤ r → ξ ∈ w.dom p → (w.f p).F ξ = 0 → w.tuple p ξ ∈ N

end ImplicitAtlas.Full.GW.AtlasFamilyDecode

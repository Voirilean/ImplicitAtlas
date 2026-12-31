import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidual

/-! Local squared contributions to Pardon, Lemma B.6.2, equation (B.6.3).
The fixed vector and patch index may affect the constant and neighbourhood. -/
noncomputable section
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.GW.AtlasFamilyResidual

local instance linModTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance linZTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

variable {I : Context} {g : G I}

/-- The actual realized linearized residual, with the original pregluing. -/
def kernelDefect (w : W g) (p : g.D.P) (x : w.K) : g.Form p :=
  w.form p ((w.f p).D (w.pre p x))

/-- Compact disk contribution for one fixed central kernel element. -/
def LinearCoreBound : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → ∀ (x : w.K) (i : Fin g.c.m),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ a : ℝ,
      CompactSq (g.D.k - 1) (g.coreForm p (kernelDefect w p x) i) a →
      a ≤ C * ((family I g w σ).rate p) ^ 2

/-- One plumbing neck, including both ends when the node persists. -/
def LinearNeckBound : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → ∀ (x : w.K) (j : Fin g.D.N),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ b : ℝ,
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (kernelDefect w p x) j) 0 b →
      b ≤ C * ((family I g w σ).rate p) ^ 2

end ImplicitAtlas.Full.GW.AtlasFamilyResidual
end

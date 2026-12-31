import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearResidual

/-! Local inputs for linearization on the thick part of the curve. In both
statements the interval of agreement of a line germ may depend on p. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open AN EL DM Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
variable {I : Context} {g : G I} {w : W g}

/-- A moving tuple into the total space, with actual values along
the germ of every preglued line. It need not be constant in t. -/
def Tracks (x : w.K) (m : Fin I.r → g.D.P × ℝ → g.D.S.P.T) : Prop :=
  ∀ᶠ p in 𝓝 (0 : g.D.P),
    (∀ j, ContMDiffAt 𝓘(ℝ,g.D.P × ℝ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞ (m j) (p,0)) ∧
    (∀ᶠ q : g.D.P × ℝ in 𝓝 (p,0), ∀ j, m j q ∈ g.D.reg ∧ g.D.S.P.F.proj (m j q) = g.D.base q.1) ∧
    ∀ᶠ t : ℝ in 𝓝 0, ∀ j, m j (p,t) = (w.pts p (t • w.pre p x) j).val

def MovingPoints : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → ∀ x : w.K, ∃ m, Tracks (w := w) x m

/-- The actual nonlinear equation admits a smooth local expression before
taking its derivative. This is required only on each fixed p-line near zero,
so no uniform pregluing norm bound is built into the statement. -/
def DiskExpression : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ → ∀ (x : w.K) (i : Fin g.c.m) (m), Tracks (w := w) x m →
    ∀ l : Fin 2 × G.UnitFrame (I := I),
    ∃ R : (g.D.P × PlaneCoord) × ℝ → ℝ, ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ z ∈ disk 2, ContDiffAt ℝ ∞ R ((p,z),0) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ η, w.ResidueAt p (t • w.pre p x) η →
        R ((p,z),t) = g.coreForm p (w.form p η) i z l

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core

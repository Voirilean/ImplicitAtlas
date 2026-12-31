import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-!
# Split Interface for `AtlasFamily.Residual` (Pardon B.6.1–3, B.8.2)

Decomposes `ImplicitAtlas.Full.GW.AtlasFamily.Residual` into four independent sub-problems:
1. `ZeroResidualBound` (Pardon B.6.1): preglued zero-section residual bound near `0`.
2. `KernelLinearizedBound` (Pardon B.6.3): linearized defect of preglued kernel vectors near `0`.
3. `PregluedSmallBound` (Pardon B.6.2): uniform smallness of preglued kernel vectors near `0`.
4. `UniformDifferentialBound` (Pardon B.8.2): uniform differential / quadratic error estimate near `0`.
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily
open Topology Filter AN

namespace ImplicitAtlas.Full.GW.AtlasFamilyResidual

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

/-- Pardon B.6.1: preglued zero-section residual bound near `0`. -/
def ZeroResidualBound : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P),
      ‖(w.f p).F 0‖ ≤ C * (family I g w σ).rate p

/-- Pardon B.6.3: linearized defect of preglued kernel vectors near `0`. -/
def KernelLinearizedBound : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ κ : BasedDirections (w.f 0).F, ‖(w.f p).D (w.pre p κ)‖ ≤ C * (family I g w σ).rate p * ‖κ‖

/-- Pardon B.6.2: preglued kernel vectors are uniformly small near `0`. -/
def PregluedSmallBound : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ →
    PregluedSmall (𝓝 0) w.f (w.f 0).F w.pre

/-- Pardon B.8.2: uniform differential / quadratic error estimate near `0`. -/
def UniformDifferentialBound : Prop :=
  ∀ (I : Context) (g : G I) (w : W g) (σ : Sites w),
    g.Good → w.Good → Indexed σ →
    (family I g w σ).Differential

end ImplicitAtlas.Full.GW.AtlasFamilyResidual

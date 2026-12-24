import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Residue.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Local.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set Metric MeasureTheory
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.ResidueAux
namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- For the holomorphic line bundle of a divisor, express a smooth local section
using the trivializing meromorphic factor (z-c)^(-D(x)). -/
def SmoothCoeff (D : M → ℤ) (q : M → ℂ) (x : M) (H : ℂ → ℂ) : Prop :=
  ContDiffAt ℝ ∞ H (chartAt ℂ x x) ∧
    ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      q ((chartAt ℂ x).symm z) = (z - chartAt ℂ x x) ^ (-D x) * H z

/-- A genuine chart disk large enough to contain the support of a cutoff,
avoiding every noncentral point of the finite divisor. -/
structure PoleChart (D : M → ℤ) (p : M) where
  r : ℝ
  pos : 0 < r
  chart_sub : closedBall (chartAt ℂ p p) (2*r) ⊆ (chartAt ℂ p).target
  avoids : ∀ z ∈ closedBall (chartAt ℂ p p) (2*r),
    (chartAt ℂ p).symm z ≠ p → D ((chartAt ℂ p).symm z) = 0

def PoleChart.raw (D E : M → ℤ) (p : M) (A : PoleChart D p) (x : M) : ℂ :=
  (bump p A.r x : ℂ) * (chartAt ℂ p x - chartAt ℂ p p) ^ (-E p)

def PoleChart.radial (D : M → ℤ) (p : M) (A : PoleChart D p) (z : ℂ) : ℂ :=
  beta A.r (Complex.normSq (z - chartAt ℂ p p))

/-- The Dolbeault pairing of the actual cutoff principal section with a
dual holomorphic section. The derivative of the cutoff vanishes
near the pole and outside the chart disk. -/
def PoleChart.pairing (D E : M → ℤ) (p : M) (A : PoleChart D p) (g : M → ℂ) : ℂ :=
  ∫ z : ℂ, dbar (A.radial D p) z *
    ((z - chartAt ℂ p p) ^ (-E p) *
      (g ((chartAt ℂ p).symm z) * chartFactor M p z))

/-- The D-normalized local correction is written in the E-frame by
multiplication by the local coordinate at the one enlarged point. -/
def liftCoeff (p x : M) (H : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if x = p then fun z => (z - chartAt ℂ x x) * H z else H

/-- Local equality of the actual Dolbeault derivatives of the prescribed
principal section and the embedded D-section, expressed in E-frames. -/
def Correction (D E : M → ℤ) (p : M) (A : PoleChart D p) (u : M → ℂ) : Prop :=
  ∀ x : M, ∃ H J : ℂ → ℂ,
    SmoothCoeff E (A.raw D E p) x H ∧ SmoothCoeff D u x J ∧
      dbar H =ᶠ[𝓝 (chartAt ℂ x x)] dbar (liftCoeff p x J)

/-- The two point-twist jumps of the original locked theorem. -/
def FirstJump (D E : M → ℤ) (p : M) : Prop :=
  ∃ q ∈ diffSpace M 0 E, ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 0 =
        (z - chartAt ℂ p p) ^ (-D p) * h z

def SecondJump (D E : M → ℤ) (p : M) : Prop :=
  ∃ q ∈ diffSpace M 1 (fun x => -D x), ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 1 =
        (z - chartAt ℂ p p) ^ E p * h z

def DualVanishing (D E : M → ℤ) (p : M) : Prop :=
  ∀ g ∈ diffSpace M 1 (fun x => -D x), ∃ h : ℂ → ℂ,
    AnalyticAt ℂ h (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        g ((chartAt ℂ p).symm z) * chartFactor M p z ^ 1 =
          (z - chartAt ℂ p p) ^ E p * h z

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler

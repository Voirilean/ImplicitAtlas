import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibres
import ImplicitAtlas.Specs.Full.AN.LocalEquations

/-! Pardon (B.1.7), (B.4.5–7), (B.5.1–2). The nonlinear expression below is
computed before taking an inverse image in the Banach space of forms. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open Set Topology Filter AN EL DM
namespace ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} (S : FiberSpaces g) (p : g.D.P)
abbrev Picks := S.X p → Fin I.r → g.D.C p
variable (t : Picks S p)

def moving (x : S.X p) : GWTuple g.D.S.input where
  base := g.D.base p
  map q := g.tube.exp (g.u p q) (S.fld p x q)
  pts := t x
  param := g.D.S.center.param + S.coeff p x

/-- The same ball for the local addition, branch uniqueness and transverse incidences.
Only the differential at the origin of each intersection coordinate is used. -/
def Window (R : ℝ) : Prop :=
  (∀ x : S.X p, ‖x‖ < R → x ∈ S.dom R p ∧
    (∀ i, (t x i).val ∈ g.D.reg) ∧
    ∀ i, (t x i).val ∈ g.branch i ∧
      (moving S p t x).map (t x i) ∈ (g.D.S.input.Dpt i).interior ∧
      ∃ z, (g.D.norm p).ν z = t x i ∧
        IsTransverseAt 𝓘(ℝ,ℂ) (fun q => (moving S p t x).map ((g.D.norm p).ν q))
          z (g.D.S.input.Dpt i)) ∧
  ∀ i, ∃ (j : Fin g.c.m) (u : S.X p → PlaneCoord), DifferentiableAt ℝ u 0 ∧
    ∀ᶠ x in 𝓝 (0 : S.X p), u x ∈ disk 1 ∧ t x i = g.c.pos p j (u x)

open Classical in
def raw (x : S.X p) : g.Form p := fun z v =>
  let q := (g.D.norm p).ν z
  if h : ∀ i, (t x i).val ∈ g.D.reg then
    if q.val ∈ g.D.reg then
      g.tube.pt ((moving S p t x).map q) (g.u p q)
        ((moving S p t x).residualSection g.D.S.input h z v)
    else 0
  else 0

/-- Differentiate the whole expression, including the label map and transport. -/
def variation (x : S.X p) : g.Form p := fun z v =>
  fderiv ℝ (fun y => raw S p t y z v) 0 x

def diskSq (f : g.Form p) (r : ℝ) : Prop :=
  ∃ a : Fin g.c.m → ℝ, (∀ i, CompactSq (g.D.k-1) (g.coreForm p f i) (a i)) ∧ r = ∑ i, a i

def endSq (f : g.Form p) (r : ℝ) : Prop :=
  ∃ b : Fin g.D.N → ℝ, (∀ j, CylSq false (g.D.k-1) g.D.δ (p.1 j)
    (g.neckForm p f j) 0 (b j)) ∧ r = ∑ j, b j

/-- The set U only partitions the pointwise assertions. The squared norms
still count every disk and cylinder with precisely their original overlaps. -/
def Calculus (R : ℝ) (U : Set (g.D.C p)) (sq : g.Form p → ℝ → Prop) : Prop :=
  (∀ z, (g.D.norm p).ν z ∈ U →
    ∀ v, DifferentiableAt ℝ (fun y => raw S p t y z v) 0) ∧
  (∀ x : S.X p, ‖x‖ < R → ∃ a, sq (raw S p t x) a) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ a, sq (variation S p t x) a ∧ a ≤ C * ‖x‖ ^ 2) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 (0 : S.X p), ∃ a,
    sq (raw S p t x - raw S p t 0 - variation S p t x) a ∧ a ≤ ε * ‖x‖ ^ 2

def Branches : Prop :=
  ∀ (I : Context) (g : G I) (S : FiberSpaces g), g.Good → S.Good →
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∃ t : Picks S p, Window S p t R

def Disks : Prop :=
  ∀ (I : Context) (g : G I) (S : FiberSpaces g), g.Good → S.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (t : Picks S p) (R : ℝ), 0 < R → Window S p t R →
      Calculus S p t R (g.c.core p) (diskSq p)

def Cylinders : Prop :=
  ∀ (I : Context) (g : G I) (S : FiberSpaces g), g.Good → S.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (t : Picks S p) (R : ℝ), 0 < R → Window S p t R →
      Calculus S p t R (g.c.core p)ᶜ (endSq p)

end ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
end

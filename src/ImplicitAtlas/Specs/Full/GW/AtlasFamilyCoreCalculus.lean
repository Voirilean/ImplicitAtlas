import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff

noncomputable section
open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open Set Topology Filter AN EL

namespace ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Out (n : ℕ) := Fin 2 × Fin n → ℝ
abbrev Mark (q : ℕ) := Fin q → PlaneCoord
abbrev Args (P E : Type) (q n : ℕ) :=
  P × PlaneCoord × E × Mark q × Vec n × (PlaneCoord →L[ℝ] Vec n)

variable {P E X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {q n m : ℕ}

def arg (p : P) (e : X →L[ℝ] E) (t : Fin q → X → PlaneCoord)
    (u : X →ₗ[ℝ] (PlaneCoord → Vec n)) (x : X) (z : PlaneCoord) : Args P E q n :=
  (p,z,e x,fun j => t j x,u x z,fderiv ℝ (u x) z)

/-- The compact set on which uniformity is needed, strictly inside the chart domain. -/
def CentreSmooth (A : Args P E q n → Out n) : Prop :=
  ∀ z ∈ Metric.closedBall (0 : PlaneCoord) 1, ∀ t : Mark q,
    (∀ j, t j ∈ Metric.closedBall (0 : PlaneCoord) 1) →
    ContDiffAt ℝ ∞ A (0,z,0,t,0,0)

/-- Classical representatives of the lower derivatives on the open buffer. -/
def BufferRegular : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → ∀ (u : PlaneCoord → Vec n) (a : ℝ), CompactSq k u a →
    ∀ l : ℕ, l + 2 ≤ k → ContDiffOn ℝ l u (disk 2)

variable {I : Context} {g : G I}

def field (w : W g) (p : g.D.P) (i : Fin g.c.m) :
    (w.f p).X →ₗ[ℝ] (PlaneCoord → I.R) where
  toFun x := g.coreField p (w.fld p x) i
  map_add' x y := by funext z; simp only [G.coreField, map_add, Pi.add_apply]
  map_smul' c x := by funext z; simp only [G.coreField, map_smul, Pi.smul_apply,
    RingHom.id_apply]

/-- A first-order coordinate expression, including all moving marks as independent slots. -/
def CoordinateExpression : Prop :=
  ∀ (I : Context) (g : G I), g.Good → ∀ idx : Fin I.r → Fin g.c.m,
    ∃ A : Fin g.c.m → Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) →
      Out (Module.finrank ℝ I.V),
    (∀ i, CentreSmooth (A i)) ∧
    ∀ (w : W g) (p : g.D.P), w.EquationAt p →
      ∀ (t : Fin I.r → (w.f p).X → PlaneCoord) (x : (w.f p).X), x ∈ w.dom p →
        (∀ j, t j x ∈ disk 1 ∧ w.pts p x j = g.c.pos p (idx j) (t j x)) →
        ∀ i, DifferentiableOn ℝ (field w p i x) (disk 2) →
        ∀ z ∈ disk 2,
          ContDiffAt ℝ ∞ (A i) (arg p (w.coeff p) t (field w p i) x z) ∧
          A i (arg p (w.coeff p) t (field w p i) x z) =
            g.coreForm p (w.form p ((w.f p).F x)) i z

/-- A linear relation between actual functions on the buffer and their
inner-disk Hilbert jets. Nothing requires a continuous evaluation outside disk 1. -/
def Lift (k : ℕ) (r M : ℝ) (f : X → PlaneCoord → Out n) : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (S : Submodule ℝ ((PlaneCoord → Out n) × Y))
    (F : X → Y) (D : X → X →L[ℝ] Y),
    (∀ y ∈ S, ∃ a, CompactSq k y.1 a ∧ a ≤ ‖y.2‖ ^ 2) ∧
    ∀ x ∈ Metric.ball (0 : X) r,
      HasFDerivAt F (D x) x ∧
      (∃ H : X →L[ℝ] X →L[ℝ] Y, HasFDerivAt D H x ∧ ‖H‖ ≤ M) ∧
      (f x, F x) ∈ S ∧
      ∀ h, ∃ d, (d, D x h) ∈ S ∧ ∀ z ∈ disk 2,
        HasDerivAt (fun s : ℝ => f (x + s • h) z) (d z) 0

/-- Local nonlinear superposition for smooth finite-dimensional functions
of a first jet, with bounded C² parameters and quantitative inner-disk control. -/
def Superposition : Prop :=
  ∀ (P E : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (q n m k : ℕ), 6 ≤ k →
    ∀ A : Fin m → Args P E q n → Out n, (∀ i, CentreSmooth (A i)) →
    ∀ R B : ℝ, 0 < R → 0 < B →
    ∃ r M : ℝ, 0 < r ∧ r ≤ R ∧ 0 < M ∧ ∀ᶠ p in 𝓝 (0 : P), ∀ i,
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (e : X →L[ℝ] E) (t : Fin q → X → PlaneCoord)
        (u : X →ₗ[ℝ] (PlaneCoord → Vec n)),
      (∀ x, ‖e x‖ ≤ B * ‖x‖) →
      (∀ j, ContDiffOn ℝ 2 (t j) (Metric.ball 0 R) ∧
        ∀ x ∈ Metric.ball (0 : X) R, t j x ∈ disk 1 ∧
          ‖fderiv ℝ (t j) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 (t j) x‖ ≤ B) →
      (∀ x, ∃ a, CompactSq k (u x) a ∧ a ≤ ‖x‖ ^ 2) →
      (∀ x, ∀ l : ℕ, l + 2 ≤ k → ContDiffOn ℝ l (u x) (disk 2)) →
      (∀ x z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ k →
        ‖iteratedFDeriv ℝ l (u x) z‖ ≤ B * ‖x‖) →
      (∀ x ∈ Metric.ball (0 : X) R, ∀ z ∈ disk 2,
        ContDiffAt ℝ ∞ (A i) (arg p e t u x z)) →
      Lift (k-1) r M (fun x z => A i (arg p e t u x z))

end ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus

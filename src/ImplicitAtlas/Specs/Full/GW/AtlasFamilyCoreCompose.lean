import ImplicitAtlas.Specs.Full.GW.AtlasFamilyCoreCalculus
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.JetL2

noncomputable section
open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open Set Topology Filter MeasureTheory AN EL

namespace ImplicitAtlas.Full.GW.AtlasFamilyCoreCompose
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

variable {P E X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {q n m : ℕ}

/-- Uniform product neighbourhood of `(0, closedBall 0 1, 0, closedBall^q, 0, 0)` on which `A`
is smooth with uniformly bounded iterated Fréchet derivatives up to order `k + 1`. -/
def Hood (q n : ℕ) (ρ : ℝ) : Set (Args P E q n) :=
  {a | ‖a.1‖ < ρ ∧ a.2.1 ∈ Metric.ball (0 : PlaneCoord) (1 + ρ) ∧
    ‖a.2.2.1‖ < ρ ∧ (∀ j, a.2.2.2.1 j ∈ Metric.ball (0 : PlaneCoord) (1 + ρ)) ∧
    ‖a.2.2.2.2.1‖ < ρ ∧ ‖a.2.2.2.2.2‖ < ρ}

/-- Directional derivative of `arg p e t u _ z` at `x` in direction `h`. -/
def darg (e : X →L[ℝ] E) (t : Fin q → X → PlaneCoord)
    (u : X →ₗ[ℝ] (PlaneCoord → Vec n)) (x h : X) (z : PlaneCoord) : Args P E q n :=
  (0, 0, e h, fun j => fderiv ℝ (t j) x h, u h z, fderiv ℝ (u h) z)

/-- Pointwise directional derivative of `x ↦ A (arg p e t u x z)` at `x` in direction `h`. -/
def dirDeriv (A : Args P E q n → Out n) (p : P) (e : X →L[ℝ] E)
    (t : Fin q → X → PlaneCoord) (u : X →ₗ[ℝ] (PlaneCoord → Vec n))
    (x h : X) (z : PlaneCoord) : Out n :=
  fderiv ℝ A (arg p e t u x z) (darg e t u x h z)

/-- Compactness extraction of a uniform open neighbourhood `Hood q n ρ` on which all `A i` are
smooth with uniform bounds on all iterated Fréchet derivatives up to order `k + 1`. -/
def CompactHood : Prop :=
  ∀ (P E : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (q n m k : ℕ),
    ∀ A : Fin m → Args P E q n → Out n, (∀ i, CentreSmooth (A i)) →
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ i,
      ContDiffOn ℝ ∞ (A i) (Hood (P := P) (E := E) q n ρ) ∧
      ∀ a ∈ Hood (P := P) (E := E) q n ρ, ∀ l : ℕ, l ≤ k + 1 →
        ‖iteratedFDeriv ℝ l (A i) a‖ ≤ C

/-- On the buffer disk `disk 2`, smooth composition `x ↦ A (arg p e t u x z)` and its pointwise
directional derivative `dirDeriv A p e t u x h z` are continuous, admit weak covariant jets
of order `k - 1` on `disk 2`, and satisfy the pointwise directional derivative identity. -/
def BufferJet : Prop :=
  ∀ (P E X : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q n k : ℕ), 6 ≤ k →
    ∀ (A : Args P E q n → Out n) (p : P) (e : X →L[ℝ] E)
      (t : Fin q → X → PlaneCoord) (u : X →ₗ[ℝ] (PlaneCoord → Vec n)) (R : ℝ),
    0 < R →
    (∀ j, ContDiffOn ℝ 2 (t j) (Metric.ball 0 R)) →
    (∀ x, ∀ l : ℕ, l + 2 ≤ k → ContDiffOn ℝ l (u x) (disk 2)) →
    (∀ x ∈ Metric.ball (0 : X) R, ∀ z ∈ disk 2,
      ContDiffAt ℝ ∞ A (arg p e t u x z)) →
    ∀ x ∈ Metric.ball (0 : X) R,
      ContinuousOn (fun z => A (arg p e t u x z)) (disk 2) ∧
      (∃ J, HasCovJet (disk 2) 0 (k - 1) (fun z => A (arg p e t u x z)) J) ∧
      ∀ h : X,
        ContinuousOn (dirDeriv A p e t u x h) (disk 2) ∧
        (∃ J, HasCovJet (disk 2) 0 (k - 1) (dirDeriv A p e t u x h) J) ∧
        ∀ z ∈ disk 2,
          HasDerivAt (fun s : ℝ => A (arg p e t u (x + s • h) z))
            (dirDeriv A p e t u x h z) 0

/-- Given uniform derivative bounds on `Hood q n ρ`, constructs the `C²` Hilbert-valued map
`F` and its derivative `D` with uniform `‖H‖ ≤ M` on `Metric.ball 0 r`, representing
`A i (arg p e t u x _)` and `dirDeriv (A i) p e t u x h _` on `disk 1`. -/
def InnerSuperposition : Prop :=
  ∀ (P E : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q n m k : ℕ), 6 ≤ k →
    ∀ A : Fin m → Args P E q n → Out n,
    ∀ ρ C R B : ℝ, 0 < ρ → 0 < C → 0 < R → 0 < B →
    (∀ i, ContDiffOn ℝ ∞ (A i) (Hood (P := P) (E := E) q n ρ) ∧
      ∀ a ∈ Hood (P := P) (E := E) q n ρ, ∀ l : ℕ, l ≤ k + 1 →
        ‖iteratedFDeriv ℝ l (A i) a‖ ≤ C) →
    ∃ r M : ℝ, 0 < r ∧ r ≤ R ∧ 0 < M ∧ ∀ p : P, ‖p‖ < ρ → ∀ i,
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
      ∃ (F : X → Hilbert (Fin 2 × Fin n) (k - 1) (volume.restrict (disk 1)))
        (D : X → X →L[ℝ] Hilbert (Fin 2 × Fin n) (k - 1) (volume.restrict (disk 1))),
      ∀ x ∈ Metric.ball (0 : X) r,
        HasFDerivAt F (D x) x ∧
        (∃ H : X →L[ℝ] X →L[ℝ] Hilbert (Fin 2 × Fin n) (k - 1) (volume.restrict (disk 1)),
          HasFDerivAt D H x ∧ ‖H‖ ≤ M) ∧
        Rep (disk 1) 0 (fun _ => 0) (fun z => A i (arg p e t u x z)) (F x) ∧
        ∀ h : X, Rep (disk 1) 0 (fun _ => 0) (dirDeriv (A i) p e t u x h) (D x h)

end ImplicitAtlas.Full.GW.AtlasFamilyCoreCompose

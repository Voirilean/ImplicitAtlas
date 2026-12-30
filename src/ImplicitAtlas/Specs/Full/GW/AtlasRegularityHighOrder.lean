import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open Set

namespace ImplicitAtlas.Full.GW.AtlasRegularityHighOrder

section RawSplit
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Model a k p}

/-- Parallel-transported Cauchy-Riemann term of `raw`. -/
def rawDbar (c : Coordinates M) (t : M.U) : NormalizedSections J a.domain a.u :=
  let u := vary c t
  fun z v =>
    c.transport (a.u (a.domain.curve.ν z)) (M.ξ t (a.domain.curve.ν z))
      (normalizedDbar J a.domain.curve.surface a.domain.curve.ν u z v)

/-- Parallel-transported perturbation term of `raw`. -/
def rawPert (c : Coordinates M) (φ : M.U → Lifts a) (q : M.U × M.E) :
    NormalizedSections J a.domain a.u :=
  let u := vary c q.1
  let R := residual 0 (fun i => (α i).pulled a.domain u (φ q.1 i)) (M.coeff q.2)
  fun z v =>
    c.transport (a.u (a.domain.curve.ν z)) (M.ξ q.1 (a.domain.curve.ν z)) (R z v)

end RawSplit

/-- Sub-obligation 1: high-order moving fibre identification `φ` on a shrunken radius. -/
def MovingLift : Prop :=
  ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M_symp : ClosedSymplectic E X) (atlas : ThickeningAtlas) (J : TameJ M_symp) (β : H₂ X)
    (g n : ℕ), atlas.Holomorphic →
    ∀ (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
      (A : Finset Idx) (a : StableThickened J β (FinFam data A))
      (k : ℕ) (p : ℝ) (l : ℕ), EL.evaluationOrder k (max 1 l) p →
      letI := J.ac.manifold
      ∀ (M : Model a.val k p) (c : Coordinates M)
        (O : Set (TangentBundle 𝓘(ℝ, E) X)),
        IsOpen O →
        (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) X) ∈ O) →
        ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
          (fun t : TangentBundle 𝓘(ℝ, E) X => c.exp t.1 t.2) O →
        ∃ R : Set M.U, IsOpen R ∧ 0 ∈ R ∧ R ⊆ c.radius ∧
          ∃ φ : M.U → Lifts a.val,
            ExtendsOn c R φ ∧
            ∀ i, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U))
              𝓘(ℝ, DM.TotalModel g (n + (FinFam data A i).r)) (max 1 l : ℕ)
              (fun q : a.val.domain.curve.N × M.U => φ q.2 i (a.val.domain.curve.ν q.1))
              (Set.univ ×ˢ R)

/-- Sub-obligation 2: high-order smoothness of the `∂̄` term into `M.Y`. -/
def DbarSmooth : Prop :=
  ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M_symp : ClosedSymplectic E X) (atlas : ThickeningAtlas) (J : TameJ M_symp) (β : H₂ X)
    (g n : ℕ), atlas.Holomorphic →
    ∀ (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
      (A : Finset Idx) (a : StableThickened J β (FinFam data A))
      (k : ℕ) (p : ℝ) (l : ℕ), EL.evaluationOrder k (max 1 l) p →
      letI := J.ac.manifold
      ∀ (M : Model a.val k p) (c : Coordinates M)
        (O : Set (TangentBundle 𝓘(ℝ, E) X)),
        IsOpen O →
        (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) X) ∈ O) →
        ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
          (fun t : TangentBundle 𝓘(ℝ, E) X => c.exp t.1 t.2) O →
        ∃ R : Set M.U, IsOpen R ∧ 0 ∈ R ∧ R ⊆ c.radius ∧
          ∃ F_dbar : M.U → M.Y,
            ContDiffOn ℝ (max 1 l : ℕ) F_dbar R ∧
            ∀ t ∈ R, M.η (F_dbar t) = rawDbar c t

/-- Sub-obligation 3: high-order smoothness of the perturbation term given a smooth moving lift. -/
def PertSmooth : Prop :=
  ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M_symp : ClosedSymplectic E X) (atlas : ThickeningAtlas) (J : TameJ M_symp) (β : H₂ X)
    (g n : ℕ), atlas.Holomorphic →
    ∀ (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
      (A : Finset Idx) (a : StableThickened J β (FinFam data A))
      (k : ℕ) (p : ℝ) (l : ℕ), EL.evaluationOrder k (max 1 l) p →
      letI := J.ac.manifold
      ∀ (M : Model a.val k p) (c : Coordinates M)
        (O : Set (TangentBundle 𝓘(ℝ, E) X)),
        IsOpen O →
        (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) X) ∈ O) →
        ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
          (fun t : TangentBundle 𝓘(ℝ, E) X => c.exp t.1 t.2) O →
        ∀ (R : Set M.U), IsOpen R → 0 ∈ R → R ⊆ c.radius →
          ∀ (φ : M.U → Lifts a.val),
            ExtendsOn c R φ →
            (∀ i, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U))
              𝓘(ℝ, DM.TotalModel g (n + (FinFam data A i).r)) (max 1 l : ℕ)
              (fun q : a.val.domain.curve.N × M.U => φ q.2 i (a.val.domain.curve.ν q.1))
              (Set.univ ×ˢ R)) →
            ∃ R' : Set M.U, IsOpen R' ∧ 0 ∈ R' ∧ R' ⊆ R ∧
              ∃ F_pert : M.U × M.E → M.Y,
                ContDiffOn ℝ (max 1 l : ℕ) F_pert (R' ×ˢ Set.univ) ∧
                ∀ q : M.U × M.E, q.1 ∈ R' → M.η (F_pert q) = rawPert c φ q

end ImplicitAtlas.Full.GW.AtlasRegularityHighOrder

import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.GW.StableMaps.Basic

set_option synthInstance.maxHeartbeats 200000

/-!
# Self-contained verification draft for `XT3_HF_TRAJ_COMPACT` parent reduction

Combines the proposed `TrajCompactSplit` contract with the complete zero-`sorry` parent reduction:
1. Compactness of `GraphSpace X n` and `GraphSpace X n × DM.PointedClasses 0 (2 + r)` (`r > 0`).
2. Compactness and nonemptiness of every `wholeGraph`, equivalence of `metricGraphClose` with
   `Metric.hausdorffDist < ε` (via `GW.graphClose_iff`).
3. Separability of `TopologicalSpace.NonemptyCompacts` yielding countable dense graph centres and
   a genuine Lindelöf countable subcover theorem (`exists_countable_subcover`) for `gromovTopology D`.
4. Complete zero-`sorry` proof of `@CompactSpace _ (gromovTopology D)` from sequential cluster
   points in `floerBall D b L ε` (handling empty `FloerModuli` automatically).
5. Full zero-`sorry` reduction of `GromovCompactnessStep` from the 6 flat children.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ScratchTrajCompactSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit

/-! ### Part 1: Proposed `TrajCompactSplit` contract (exact mirror of `TrajCompactSplit-draft.lean`) -/

section Contract

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

noncomputable def tameJAt (σ : AN.FloerHamiltonianSimplex M.symp n) (p : AN.FloerSimplex n) :
    GW.TameJ M where
  ac := σ.almostComplex p
  smooth := by
    letI := M.symp.manifold
    obtain ⟨F, hF, hFeq⟩ := σ.complex_smooth
    have hcomp : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X => F (p.val, v)) :=
      hF.comp_contMDiff (ContMDiff.prod_mk contMDiff_const contMDiff_id)
        (fun v => ⟨p.property, Set.mem_univ v⟩)
    have hfun :
        (fun v : TangentBundle 𝓘(ℝ, E) X =>
          (⟨v.1, (σ.almostComplex p).endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) =
        (fun v : TangentBundle 𝓘(ℝ, E) X => F (p.val, v)) :=
      funext fun v => (hFeq p v.1 v.2).symm
    change ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, (σ.almostComplex p).endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X))
    rw [hfun]
    exact hcomp
  tame := σ.tame p

noncomputable def mainPieceFloerEnergyOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (i : Fin k) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  let dom : Set (ℝ × ℝ) :=
    {q | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S}
  ∫⁻ q in dom, ENNReal.ofReal
    (AN.floerEnergyDensity σ (a.line.line i)
      (fun r : ℝ × ℝ => a.tree.mainCylinderMap a.building.map i ((r.1 : AN.AngleCircle), r.2))
      q.1 q.2)

noncomputable def bubbleBranchEnergyOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (c : a.tree.Branch) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  let i := a.tree.pieceOf c
  let p := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
  GW.surfaceEnergy (tameJAt σ p) AN.riemannSphereSurface
    (a.building.map i c) {x : AN.RiemannSphere | (c, x) ∈ S}

noncomputable def floerEnergyOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  (∑ i : Fin k, mainPieceFloerEnergyOn σ a i S) +
    ∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      bubbleBranchEnergyOn σ a c S

noncomputable def floerTotalEnergy (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) : ℝ≥0∞ :=
  floerEnergyOn σ a Set.univ

noncomputable def morseVelocityNorm (ℓ : ℝ → AN.FloerSimplex n) (s : ℝ) : ℝ :=
  ∑ j : Fin n, AN.FloerSimplex.velocity (ℓ s).val j

noncomputable def morseVariationOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  ∑ i : Fin k,
    let dom : Set (ℝ × ℝ) :=
      {q | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S}
    ∫⁻ q in dom, ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)

noncomputable def floerActivityOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  floerEnergyOn σ a S + morseVariationOn σ a S

structure UncappedOrbit (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) where
  loop : AN.FloerTime → X
  smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => loop (t : AN.FloerTime))
  ode : ∀ t, AN.IsFloerSolutionAt M.symp (σ.hamiltonian (AN.FloerSimplex.vertex v))
    (fun s : ℝ => loop (s : AN.FloerTime)) t

noncomputable def UncappedOrbit.angleLoop {σ : AN.FloerHamiltonianSimplex M.symp n}
    {v : Fin (n + 1)} (γ : UncappedOrbit σ v) : AN.AngleCircle → X :=
  fun t => γ.loop (AN.unitCircleToAngle.symm t)

noncomputable def IsRescaledMorsePath (r : ℝ) (ℓ : ℝ → AN.FloerSimplex n) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ ContDiff ℝ ⊤ (fun s => (ℓ s).val) ∧
    ∀ (s : ℝ) (j : Fin n), HasDerivAt (fun s' => (ℓ s').val j)
      (r * AN.FloerSimplex.velocity (ℓ s).val j) s

noncomputable def IsRescaledFloerOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (U : Set ℂ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u U ∧
    ∀ w ∈ U,
      (σ.almostComplex (ℓ w.re)).endo (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)) +
        (r / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (ℓ w.re) y (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (u w) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I

noncomputable def rescaledFloerDensity (σ : AN.FloerHamiltonianSimplex M.symp n)
    (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (w : ℂ) : ℝ :=
  let x := u w
  let J := (σ.almostComplex (ℓ w.re)).endo x
  let vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
  let vt := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I -
    (r / (2 * Real.pi)) • AN.hamiltonianField M.symp
      (fun y => σ.hamiltonian (ℓ w.re) y (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)) x
  (M.symp.omega x vs (J vs) + M.symp.omega x vt (J vt)) / 2

noncomputable def rescaledFloerEnergy (σ : AN.FloerHamiltonianSimplex M.symp n)
    (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (V : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ w in V, ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u w)

noncomputable def UncappedFloerEquation (σ : AN.FloerHamiltonianSimplex M.symp n)
    {k : ℕ} (T : AN.FloerCylinderTree k) (p : AN.FloerMorsePath n k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X) : Prop :=
  ∀ (i : Fin k) (c : T.Branch), T.pieceOf c = i →
    ∀ x ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i c, ∀ v : ℂ,
      floerJ σ (p.line i (T.cylinder i c x).2) (AN.unitCircleToAngle.symm (T.cylinder i c x).1)
        (map i c x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (map i c) x v, cylinderDifferential T i c x v) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (map i c) x (Complex.I * v),
        cylinderDifferential T i c x (Complex.I * v))

structure UncappedFloerTrajectory (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)) (k : ℕ) where
  tree : AN.FloerCylinderTree k
  line : AN.FloerMorsePath n k
  orbit : ∀ j : Fin (k + 1), UncappedOrbit σ (line.vertex j)
  orbit_first_loop : (orbit 0).loop = γm.loop
  orbit_last_loop : (orbit (Fin.last k)).loop = γp.loop
  map : Fin k → tree.Branch → AN.RiemannSphere → X
  map_smooth : ∀ i c, tree.pieceOf c = i →
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (map i c)
      (AN.cylinderDomain tree.main tree.negEnd tree.posEnd i c)
  map_node : ∀ nd,
    map (tree.pieceOf (tree.bubbleNode nd 0).1) (tree.bubbleNode nd 0).1 (tree.bubbleNode nd 0).2 =
      map (tree.pieceOf (tree.bubbleNode nd 0).1) (tree.bubbleNode nd 1).1 (tree.bubbleNode nd 1).2
  asymptotic_neg : ∀ i : Fin k,
    AN.TendstoLoopUniformly (tree.mainCylinderMap map i) (orbit i.castSucc).angleLoop atBot
  asymptotic_pos : ∀ i : Fin k,
    AN.TendstoLoopUniformly (tree.mainCylinderMap map i) (orbit i.succ).angleLoop atTop
  finite_energy : ∀ i : Fin k,
    AN.floerEnergy σ (line.line i)
      (fun q : ℝ × ℝ => tree.mainCylinderMap map i ((q.1 : AN.AngleCircle), q.2)) < ⊤
  equation : UncappedFloerEquation σ tree line map

noncomputable def HasStableComponent {k : ℕ} (T : AN.FloerCylinderTree k)
    (p : AN.FloerMorsePath n k) (map : Fin k → T.Branch → AN.RiemannSphere → X) : Prop :=
  (∃ i : Fin k, p.vertex i.castSucc < p.vertex i.succ) ∨
  (∃ (i : Fin k) (t : AN.AngleCircle) (s₁ s₂ : ℝ),
    T.mainCylinderMap map i (t, s₁) ≠ T.mainCylinderMap map i (t, s₂)) ∨
  (∃ (i : Fin k) (c : T.Branch), T.pieceOf c = i ∧ c ≠ T.main i ∧
    ∃ x y : AN.RiemannSphere, map i c x ≠ map i c y)

noncomputable def UncappedFloerTrajectory.wholeGraph {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k r : ℕ}
    (D : GraphMetric (GraphSpace X n))
    (U : UncappedFloerTrajectory σ γm γp k) (L : FloerAuxMarks U.tree r) :
    Set (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
  L.graph D.metric D.curves
    (fun q => (U.map (U.tree.pieceOf q.1) q.1 q.2,
      (U.tree.cylinder (U.tree.pieceOf q.1) q.1 q.2).1,
      U.line.line (U.tree.pieceOf q.1) (U.tree.cylinder (U.tree.pieceOf q.1) q.1 q.2).2))
    (fun q => q.2 ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd
      (U.tree.pieceOf q.1) q.1)

structure FloerEnergyFacts (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)) : Prop where
  energyBound : ∃ Emax : ℝ≥0, ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k),
    floerTotalEnergy σ a.toData ≤ Emax
  bubbleGap : ∃ δ : ℝ, 0 < δ ∧ ∀ (p : AN.FloerSimplex n) (u : AN.RiemannSphere → X),
    GW.IsHolomorphicOnNormalization (tameJAt σ p) AN.riemannSphereSurface id u →
    (∃ x y : AN.RiemannSphere, u x ≠ u y) →
    ENNReal.ofReal δ ≤ GW.surfaceEnergy (tameJAt σ p) AN.riemannSphereSurface u Set.univ
  cylinderGap : ∃ δ : ℝ, 0 < δ ∧ ∀ (v : Fin (n + 1)) (γ₀ γ₁ : UncappedOrbit σ v)
    (u : AN.Cylinder → X),
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ) →
    (∀ t s : ℝ,
      let x := u ((t : AN.AngleCircle), s)
      let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ)
      let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ)
      (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x vs +
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x = vt) →
    AN.TendstoLoopUniformly u γ₀.angleLoop atBot →
    AN.TendstoLoopUniformly u γ₁.angleLoop atTop →
    AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
      (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ⊤ →
    (∃ t s₁ s₂, u (t, s₁) ≠ u (t, s₂)) →
    ENNReal.ofReal δ ≤ AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
      (fun q => u ((q.1 : AN.AngleCircle), q.2))
  combinatorialBound : ∃ Kmax Bmax : ℕ, ∀ (a : StableTrajectory σ γm γp),
    a.1.1 ≤ Kmax ∧ a.1.2.tree.nBranch ≤ Bmax

structure FloerLocalFacts (σ : AN.FloerHamiltonianSimplex M.symp n) : Prop where
  meanValue : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ), IsRescaledMorsePath r ℓ →
    ∀ (u : ℂ → X) (z : ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      IsRescaledFloerOn σ ℓ t₀ r u (Metric.ball z ρ) →
      rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ) ≤ ENNReal.ofReal δ →
      rescaledFloerDensity σ ℓ t₀ r u z ≤
        C * ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2 + r ^ 2)
  compactness : ∀ (U : Set ℂ), IsOpen U →
    ∀ (ℓ : ℕ → ℝ → AN.FloerSimplex n) (ℓ₀ : ℝ → AN.FloerSimplex n)
      (t : ℕ → ℝ) (t₀ : ℝ) (r : ℕ → ℝ) (r₀ : ℝ)
      (u : ℕ → ℂ → X) (B : ℝ),
      (∀ m, IsRescaledMorsePath (r m) (ℓ m)) →
      IsRescaledMorsePath r₀ ℓ₀ →
      Tendsto r atTop (𝓝 r₀) →
      Tendsto t atTop (𝓝 t₀) →
      (∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        ∀ s ∈ K, ∀ j : Fin n, |(ℓ m s).val j - (ℓ₀ s).val j| < ε) →
      (∀ m, IsRescaledFloerOn σ (ℓ m) (t m) (r m) (u m) U) →
      (∀ m, ∀ z ∈ U, rescaledFloerDensity σ (ℓ m) (t m) (r m) (u m) z ≤ B) →
      ∃ (φ : ℕ → ℕ) (v : ℂ → X), StrictMono φ ∧ IsRescaledFloerOn σ ℓ₀ t₀ r₀ v U ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
          ∀ᶠ m in atTop, ∀ z ∈ K, (u (φ m) z, v z) ∈ N) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ U →
          Tendsto (fun m => rescaledFloerEnergy σ (ℓ (φ m)) (t (φ m)) (r (φ m)) (u (φ m)) K)
            atTop (𝓝 (rescaledFloerEnergy σ ℓ₀ t₀ r₀ v K)))
  bubbleNeck : ∃ δ : ℝ, 0 < δ ∧ ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
    ∃ T r₀ : ℝ, 0 < T ∧ 0 < r₀ ∧
      ∀ (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ), IsRescaledMorsePath r ℓ → r ≤ r₀ →
      ∀ (u : ℂ → X) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → r * ρ₂ ≤ r₀ →
        IsRescaledFloerOn σ ℓ t₀ r u {z | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} →
        rescaledFloerEnergy σ ℓ t₀ r u {z | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} ≤ ENNReal.ofReal δ →
        ∀ z w : ℂ, Real.exp T * ρ₁ < ‖z‖ → ‖z‖ < Real.exp (-T) * ρ₂ →
          Real.exp T * ρ₁ < ‖w‖ → ‖w‖ < Real.exp (-T) * ρ₂ → (u z, u w) ∈ N
  breakingNeck : ∀ v : Fin (n + 1),
    ∃ (δ : ℝ) (W : Set (AN.FloerSimplex n)),
      0 < δ ∧ IsOpen W ∧ AN.FloerSimplex.vertex v ∈ W ∧
      (∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
        ∃ T : ℝ, 0 < T ∧
          ∀ (a b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
            (∀ s ∈ Set.Ioo a b, ℓ s ∈ W) →
            IsRescaledMorsePath 1 ℓ →
            IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
              {w : ℂ | a < w.re ∧ w.re < b} →
            (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b,
              ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
                (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal δ →
            a + T < b - T →
            ∃ γ : UncappedOrbit σ v, ∀ s ∈ Set.Ioo (a + T) (b - T), ∀ t : AN.AngleCircle,
              (u (t, s), γ.angleLoop t) ∈ N) ∧
      (∀ (a : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
        IsRescaledMorsePath 1 ℓ →
        Tendsto ℓ atTop (𝓝 (AN.FloerSimplex.vertex v)) →
        IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
          {w : ℂ | a < w.re} →
        (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi a,
          ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
            (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤ →
        ∃ γ : UncappedOrbit σ v, AN.TendstoLoopUniformly u γ.angleLoop atTop) ∧
      (∀ (b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
        IsRescaledMorsePath 1 ℓ →
        Tendsto ℓ atBot (𝓝 (AN.FloerSimplex.vertex v)) →
        IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
          {w : ℂ | w.re < b} →
        (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio b,
          ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
            (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤ →
        ∃ γ : UncappedOrbit σ v, AN.TendstoLoopUniformly u γ.angleLoop atBot)

structure FloerMarkedSeq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (x : ℕ → FloerModuli σ γm γp) where
  idx : ℕ → ℕ
  mono : StrictMono idx
  rep : ℕ → StableTrajectory σ γm γp
  rep_eq : ∀ m, Quot.mk _ (rep m) = x (idx m)
  r : ℕ
  r_pos : 0 < r
  L : ∀ m, FloerAuxMarks (rep m).1.2.tree r
  C_lim : DM.StableMarked 0 (2 + r)
  rigid : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + r)) C_lim.val)
  conv : letI := D.curves.curves 0 (2 + r)
    Tendsto (fun m => DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) (L m).markedCurve) atTop
      (𝓝 (DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) C_lim))

noncomputable def FloerMarkedSeq.NoConcentration {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    (S : FloerMarkedSeq D x) : Prop :=
  letI := D.curves.points 0 (2 + S.r)
  ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
    ∀ z : DM.PointedClasses 0 (2 + S.r),
      floerActivityOn σ (S.rep m).1.2.toData
        {q : (S.rep m).1.2.tree.Preimage | dist ((S.L m).point q) z < δ} ≤ η

structure FloerLimitData {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    (S : FloerMarkedSeq D x) where
  ψ : ℕ → ℕ
  ψmono : StrictMono ψ
  k : ℕ
  limit : UncappedFloerTrajectory σ γm γp k
  L_lim : FloerAuxMarks limit.tree S.r
  L_lim_rigid : L_lim.Rigid
  base_eq : DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) L_lim.markedCurve =
    DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) S.C_lim
  hasStable : HasStableComponent limit.tree limit.line limit.map
  graph_tendsto :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves S.r)
        ((S.rep (ψ m)).1.2.toData.wholeGraph D (S.L (ψ m)))
        (limit.wholeGraph D L_lim) ε

structure CappedLimitLift {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} (T : FloerLimitData S) where
  building : AN.FloerSmoothBuilding σ T.limit.tree T.limit.line γm γp
  map_eq : building.map = T.limit.map
  orbit_loop_eq : ∀ j, (building.orbit j).loop = (T.limit.orbit j).loop

noncomputable def CappedLimitLift.toTrajectory {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} {T : FloerLimitData S}
    (U : CappedLimitLift T) : FloerTrajectory σ γm γp T.k where
  tree := T.limit.tree
  line := T.limit.line
  building := U.building
  equation := by
    intro i c hc w hw v
    have h := T.limit.equation i c hc w hw v
    rw [U.map_eq]
    exact h

omit [FiniteDimensional ℝ E] in
theorem CappedLimitLift.wholeGraph_eq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} {T : FloerLimitData S}
    (U : CappedLimitLift T) :
    U.toTrajectory.toData.wholeGraph D T.L_lim = T.limit.wholeGraph D T.L_lim := by
  unfold FloerTrajectoryData.wholeGraph UncappedFloerTrajectory.wholeGraph
  simp only [CappedLimitLift.toTrajectory, FloerTrajectory.toData, AN.FloerSmoothBuilding.value,
    U.map_eq]

end Contract

noncomputable def TrajCompactEnergyStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
    FloerEnergyFacts σ γm γp

noncomputable def TrajCompactLocalStep : Prop :=
  ContinuationAll → RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
    FloerLocalFacts σ

noncomputable def TrajCompactMarksNoLossStep : Prop :=
  ContinuationAll → TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A → GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D →
      FloerEnergyFacts σ γm γp →
      FloerLocalFacts σ →
      ∀ x : ℕ → FloerModuli σ γm γp,
        ∃ S : FloerMarkedSeq D x, S.NoConcentration

noncomputable def TrajCompactLimitStep : Prop :=
  ContinuationAll → RevisedNeckAnalysis → TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A → GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D →
      FloerEnergyFacts σ γm γp →
      FloerLocalFacts σ →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x),
        S.NoConcentration →
        Nonempty (FloerLimitData S)

noncomputable def TrajCompactCapHomologyStep : Prop :=
  CappedGeometryAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A → GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x) (T : FloerLimitData S),
        Nonempty (CappedLimitLift T)

noncomputable def TrajCompactStabilizeStep : Prop :=
  ContinuationAll → TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A → GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x)
        (ψ : ℕ → ℕ) (_hψ : StrictMono ψ) (k₀ : ℕ) (b₀ : FloerTrajectory σ γm γp k₀)
        (L₀ : FloerAuxMarks b₀.tree S.r),
        L₀.Rigid →
        DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) L₀.markedCurve =
          DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) S.C_lim →
        HasStableComponent b₀.tree b₀.line b₀.building.map →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
          metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves S.r)
            ((S.rep (ψ m)).1.2.toData.wholeGraph D (S.L (ψ m)))
            (b₀.toData.wholeGraph D L₀) ε) →
        ∃ (b : StableTrajectory σ γm γp) (r' : ℕ) (L' : FloerAuxMarks b.1.2.tree r'),
          L'.Rigid ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
            x (S.idx (ψ m)) ∈ floerBall D b L' ε

/-! ### Part 2: Zero-`sorry` topological reduction (`CountableSubcover` + `compactSpace_of_cluster`) -/

section GenericCompacts

/-- Separability of `NonemptyCompacts` on any compact metric space yields countable Hausdorff-dense
centres for any family of nonempty compact subsets. -/
private theorem exists_countable_dense_compacts {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {α : Type*} (f : α → TopologicalSpace.NonemptyCompacts Y) :
    ∃ S : Set α, S.Countable ∧ ∀ (a : α) (δ : ℝ), 0 < δ →
      ∃ c ∈ S, Metric.hausdorffDist (f c : Set Y) (f a : Set Y) < δ := by
  have hsep : TopologicalSpace.IsSeparable (Set.range f) :=
    TopologicalSpace.IsSeparable.of_separableSpace _
  obtain ⟨c, hcsub, hc, hdense⟩ := hsep.exists_countable_dense_subset
  have hpre : ∀ y ∈ c, ∃ p, f p = y := fun y hy => hcsub hy
  choose pick hpick using hpre
  have : Countable c := hc.to_subtype
  refine ⟨Set.range fun y : c => pick y.1 y.2, Set.countable_range _, fun a δ hδ => ?_⟩
  have hmem : f a ∈ closure c := hdense (Set.mem_range_self _)
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  refine ⟨pick y hy, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  have hd : dist (f a) (f (pick y hy)) < δ := by rw [hpick]; exact hdist
  rw [dist_comm] at hd
  exact hd

end GenericCompacts

section CountableSubcover

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Compactness of the ordered simplex `AN.FloerSimplex n`. -/
theorem compactSpace_floerSimplex (n : ℕ) : CompactSpace (AN.FloerSimplex n) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : AN.floerSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    exact hx.2 i
  have hclosed : IsClosed (AN.floerSimplex n) := by
    have heq : AN.floerSimplex n =
        (⋂ p : {p : Fin n × Fin n // p.1 ≤ p.2}, {x : Fin n → ℝ | x p.1.1 ≤ x p.1.2}) ∩
        (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} ∩ {x : Fin n → ℝ | x i ≤ 1}) := by
      ext x
      simp only [AN.floerSimplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Subtype.forall, Prod.forall, Monotone]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun p => ?_) (isClosed_iInter fun i => ?_)
    · exact isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)
    · exact (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Compactness of `GraphSpace X n = X × S¹ × Δⁿ` for any closed symplectic manifold `M`. -/
theorem compactSpace_graphSpace (M : GW.ClosedSymplectic E X) (n : ℕ) :
    CompactSpace (GraphSpace X n) := by
  let eA : AN.AngleCircle ≃ₜ Circle :=
    AddCircle.homeomorphCircle (by positivity : (2 * Real.pi) ≠ 0)
  have hCA : CompactSpace AN.AngleCircle := eA.symm.compactSpace
  have hCS : CompactSpace (AN.FloerSimplex n) := compactSpace_floerSimplex n
  exact @instCompactSpaceProd X (AN.AngleCircle × AN.FloerSimplex n) _ _ M.compact
    (@instCompactSpaceProd AN.AngleCircle (AN.FloerSimplex n) _ _ hCA hCS)

/-- Compactness of the product metric space `GraphSpace X n × DM.PointedClasses 0 (2 + r)` for
every `r > 0` under `Genus0DMData C A` and `D.curves = C`. -/
theorem compactSpace_product {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) (n : ℕ)
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C) {r : ℕ} (hr : 0 < r) :
    @CompactSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r))
      (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  have hstab : DM.stableRange 0 (2 + r) := by
    unfold DM.stableRange
    omega
  have hP : @CompactSpace (DM.PointedClasses 0 (2 + r))
      (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [hD]
    exact (hData.atlas r hstab).2.2.1
  have hG : @CompactSpace (GraphSpace X n)
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [D.compatible]
    exact compactSpace_graphSpace M n
  have htop : (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
        D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    FloerAuxMarks.productMetric_topology D.metric D.curves r
  rw [htop]
  exact @instCompactSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
    D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hG hP

/-- Every `wholeGraph` is compact in the product metric space for `r > 0`. -/
theorem wholeGraph_compact {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    {k r : ℕ} (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r) :
    @IsCompact _
      (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (a.wholeGraph D L) := by
  have hcomp : @CompactSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r))
      (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    compactSpace_product hData M n D hD L.positive
  have hcl : @IsClosed _
      (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (a.wholeGraph D L) := by
    rw [FloerAuxMarks.productMetric_topology D.metric D.curves r]
    exact @isClosed_closure (GraphSpace X n × DM.PointedClasses 0 (2 + r)) _
      (@instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
        D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
  exact @IsClosed.isCompact (GraphSpace X n × DM.PointedClasses 0 (2 + r))
    (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (a.wholeGraph D L) hcomp hcl

/-- Every `wholeGraph` is nonempty (witnessed by `(0, 0)` on the main cylinder of piece `0`). -/
theorem wholeGraph_nonempty {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n))
    {k r : ℕ} (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r) :
    (a.wholeGraph D L).Nonempty := by
  let i : Fin k := ⟨0, a.tree.one_le⟩
  let x := (a.tree.mainEquiv i).symm ((0 : AN.AngleCircle), (0 : ℝ))
  let q : a.tree.Preimage := (a.tree.main i, x.1)
  have hdom : q.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf q.1) q.1 := by
    have hp : a.tree.pieceOf q.1 = i := a.tree.main_piece i
    rw [hp]
    change x.1 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i)
    simp only [AN.cylinderDomain, if_true, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact x.2
  refine ⟨((a.building.value q,
    (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1,
    a.line.line (a.tree.pieceOf q.1) (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2),
    L.point q), ?_⟩
  exact (@subset_closure (GraphSpace X n × DM.PointedClasses 0 (2 + r)) _
    (@instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace))
    ⟨q, hdom, rfl⟩

/-- `metricGraphClose` on `wholeGraph`s is equivalent to `Metric.hausdorffDist < ε`. -/
theorem wholeGraph_close_iff {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    {k₁ k₂ r : ℕ}
    (a₁ : FloerTrajectoryData σ γm γp k₁) (L₁ : FloerAuxMarks a₁.tree r)
    (a₂ : FloerTrajectoryData σ γm γp k₂) (L₂ : FloerAuxMarks a₂.tree r) (ε : ℝ) :
    metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
      (a₁.wholeGraph D L₁) (a₂.wholeGraph D L₂) ε ↔
    letI := FloerAuxMarks.productMetric D.metric D.curves r
    Metric.hausdorffDist (a₁.wholeGraph D L₁) (a₂.wholeGraph D L₂) < ε := by
  letI := FloerAuxMarks.productMetric D.metric D.curves r
  exact GW.graphClose_iff
    (wholeGraph_compact hData M D hD a₁ L₁) (wholeGraph_compact hData M D hD a₂ L₂)
    (wholeGraph_nonempty D a₁ L₁) (wholeGraph_nonempty D a₂ L₂)

/-- Countable Hausdorff-dense centres among all `r`-marked graphs of stable trajectories. -/
theorem exists_countable_centres {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C) (r : ℕ) (hr : 0 < r) :
    ∃ S : Set (Σ a : StableTrajectory σ γm γp, FloerAuxMarks a.1.2.tree r), S.Countable ∧
      ∀ (a : StableTrajectory σ γm γp) (L : FloerAuxMarks a.1.2.tree r) (δ : ℝ), 0 < δ →
        ∃ c ∈ S,
          letI := FloerAuxMarks.productMetric D.metric D.curves r
          Metric.hausdorffDist (c.1.1.2.toData.wholeGraph D c.2)
            (a.1.2.toData.wholeGraph D L) < δ := by
  letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
    FloerAuxMarks.productMetric D.metric D.curves r
  haveI : CompactSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
    compactSpace_product hData M n D hD hr
  let f : (Σ a : StableTrajectory σ γm γp, FloerAuxMarks a.1.2.tree r) →
      @TopologicalSpace.NonemptyCompacts (GraphSpace X n × DM.PointedClasses 0 (2 + r))
        (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    fun p =>
      ⟨⟨p.1.1.2.toData.wholeGraph D p.2, wholeGraph_compact hData M D hD p.1.1.2.toData p.2⟩,
        wholeGraph_nonempty D p.1.1.2.toData p.2⟩
  obtain ⟨S, hS, hdense⟩ := @exists_countable_dense_compacts
    (GraphSpace X n × DM.PointedClasses 0 (2 + r))
    (FloerAuxMarks.productMetric D.metric D.curves r)
    (compactSpace_product hData M n D hD hr) _ f
  exact ⟨S, hS, fun a L δ hδ => hdense ⟨a, L⟩ δ hδ⟩

/-- Genuine Lindelöf countable-subcover theorem for `gromovTopology D`: every open cover of
`FloerModuli σ γm γp` admits a countable subcover. -/
theorem exists_countable_subcover {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    (hBalls : BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D)
    {ι : Type*} (U : ι → Set (FloerModuli σ γm γp))
    (hU : ∀ i, @IsOpen _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D) (U i))
    (hcov : Set.univ ⊆ ⋃ i, U i) :
    ∃ I : Set ι, I.Countable ∧ Set.univ ⊆ ⋃ i ∈ I, U i := by
  have hcentres : ∀ r : ℕ,
      ∃ S : Set (Σ a : StableTrajectory σ γm γp, FloerAuxMarks a.1.2.tree r), S.Countable ∧
        (0 < r → ∀ (a : StableTrajectory σ γm γp) (L : FloerAuxMarks a.1.2.tree r) (δ : ℝ),
          0 < δ → ∃ c ∈ S,
            letI := FloerAuxMarks.productMetric D.metric D.curves r
            Metric.hausdorffDist (c.1.1.2.toData.wholeGraph D c.2)
              (a.1.2.toData.wholeGraph D L) < δ) := by
    intro r
    by_cases hr : 0 < r
    · obtain ⟨S, hS, h⟩ := exists_countable_centres hData M D hD r hr
      exact ⟨S, hS, fun _ => h⟩
    · exact ⟨∅, Set.countable_empty, fun h => absurd h hr⟩
  choose S hS hdense using hcentres
  have : ∀ r, Countable (S r) := fun r => (hS r).to_subtype
  let good : (Σ r : ℕ, S r × ℕ) → Prop := fun t =>
    ∃ i, floerBall D t.2.1.1.1 t.2.1.1.2 (1 / ((t.2.2 : ℝ) + 1)) ⊆ U i
  have : Countable {t // good t} := inferInstance
  choose pick hpick using fun t : {t // good t} => t.2
  refine ⟨Set.range pick, Set.countable_range _, fun x _ => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  obtain ⟨a, ha⟩ := Quot.exists_rep x
  obtain ⟨r, L, hL⟩ := hBalls.rigid a
  have hopen : FloerGromovOpen D (U i) := (floerGromovOpen_iff D (U i)).mp (hU i)
  obtain ⟨ε, hε, hVU⟩ := hopen a (ha.symm ▸ hi) r L hL
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨c, hc, hdist⟩ := hdense r L.positive a L (1 / ((m : ℝ) + 1)) hpos
  letI := FloerAuxMarks.productMetric D.metric D.curves r
  have hfin : ∀ {k₁ k₂ : ℕ} (b₁ : FloerTrajectoryData σ γm γp k₁) (K₁ : FloerAuxMarks b₁.tree r)
      (b₂ : FloerTrajectoryData σ γm γp k₂) (K₂ : FloerAuxMarks b₂.tree r),
      EMetric.hausdorffEdist (b₁.wholeGraph D K₁) (b₂.wholeGraph D K₂) ≠ ⊤ := fun b₁ K₁ b₂ K₂ =>
    Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded
      (wholeGraph_nonempty D b₁ K₁) (wholeGraph_nonempty D b₂ K₂)
      (wholeGraph_compact hData M D hD b₁ K₁).isBounded
      (wholeGraph_compact hData M D hD b₂ K₂).isBounded
  have hsub : floerBall D c.1 c.2 (1 / ((m : ℝ) + 1)) ⊆ floerBall D a L ε := by
    rintro y ⟨b, hb, K, hK⟩
    refine ⟨b, hb, K, (wholeGraph_close_iff hData M D hD b.1.2.toData K a.1.2.toData L ε).mpr ?_⟩
    have h1 := (wholeGraph_close_iff hData M D hD b.1.2.toData K c.1.1.2.toData c.2 _).mp hK
    have h2 := Metric.hausdorffDist_triangle
      (s := b.1.2.toData.wholeGraph D K)
      (t := c.1.1.2.toData.wholeGraph D c.2)
      (u := a.1.2.toData.wholeGraph D L)
      (hfin b.1.2.toData K c.1.1.2.toData c.2)
    linarith only [h1, h2, hdist, hm]
  have hgood : good ⟨r, ⟨c, hc⟩, m⟩ := ⟨i, hsub.trans hVU⟩
  have hx : x ∈ floerBall D c.1 c.2 (1 / ((m : ℝ) + 1)) := by
    refine ⟨a, ha, L, (wholeGraph_close_iff hData M D hD a.1.2.toData L c.1.1.2.toData c.2 _).mpr ?_⟩
    rwa [Metric.hausdorffDist_comm]
  exact Set.mem_iUnion₂.mpr ⟨pick ⟨_, hgood⟩, Set.mem_range_self _, hpick ⟨_, hgood⟩ hx⟩

/-- Sequential cluster points in `floerBall` imply `@CompactSpace _ (gromovTopology D)`.
Empty `FloerModuli` (including `X = Empty`, `dim E = 0` at `n = 0`, etc.) is handled directly
without requiring `Nonempty`. -/
theorem compactSpace_of_cluster {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    (hBalls : BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D)
    (hcl : ∀ x : ℕ → FloerModuli σ γm γp,
      ∃ (b : StableTrajectory σ γm γp) (r : ℕ) (L : FloerAuxMarks b.1.2.tree r),
        L.Rigid ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m, N ≤ m ∧ x m ∈ floerBall D b L ε) :
    @CompactSpace _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D) := by
  letI : TopologicalSpace (FloerModuli σ γm γp) := gromovTopology D
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hU hcov
  obtain ⟨I, hI, hIcov⟩ := exists_countable_subcover hData M D hD hBalls U hU hcov
  by_contra hno
  push_neg at hno
  rcases I.eq_empty_or_nonempty with hIe | hIne
  · refine hno ∅ (hIcov.trans ?_)
    simp [hIe]
  obtain ⟨e, he⟩ := hI.exists_eq_range hIne
  have hmiss : ∀ m : ℕ, ∃ x : FloerModuli σ γm γp, ∀ j ≤ m, x ∉ U (e j) := by
    intro m
    obtain ⟨x, -, hx⟩ := Set.not_subset.mp (hno ((Finset.range (m + 1)).image e))
    refine ⟨x, fun j hj hxj => hx (Set.mem_iUnion₂.mpr ⟨e j, ?_, hxj⟩)⟩
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr (by omega))
  choose x hx using hmiss
  obtain ⟨b, r, L, hL, hb⟩ := hcl x
  obtain ⟨i, hiI, hbi⟩ := Set.mem_iUnion₂.mp (hIcov (Set.mem_univ (Quot.mk _ b)))
  obtain ⟨J₀, rfl⟩ : ∃ J₀, e J₀ = i := by rwa [he] at hiI
  have hopen : FloerGromovOpen D (U (e J₀)) := (floerGromovOpen_iff D (U (e J₀))).mp (hU (e J₀))
  obtain ⟨ε, hε, hsub⟩ := hopen b hbi r L hL
  obtain ⟨m, hm, hmem⟩ := hb ε hε J₀
  exact hx m J₀ hm (hsub hmem)

end CountableSubcover

/-! ### Part 3: Full parent reduction of `GromovCompactnessStep` from the 6 flat children -/

theorem test_reduction
    (hEnergy : TrajCompactEnergyStep)
    (hLocal : TrajCompactLocalStep)
    (hMarks : TrajCompactMarksNoLossStep)
    (hLimit : TrajCompactLimitStep)
    (hCap : TrajCompactCapHomologyStep)
    (hStab : TrajCompactStabilizeStep) :
    GromovCompactnessStep := by
  intro hCont hCapGeom hNeck hTree C A hData hFib E _ _ _ X _ _ M n σ γm γp D hD hBalls
  have hEF : FloerEnergyFacts σ γm γp := hEnergy hCont hCapGeom hNeck E X M n σ γm γp
  have hLF : FloerLocalFacts σ := hLocal hCont hNeck E X M n σ
  refine compactSpace_of_cluster hData M D hD hBalls ?_
  intro x
  obtain ⟨S, hNoConc⟩ := hMarks hCont hTree C A hData hFib E X M n σ γm γp D hD hBalls hEF hLF x
  obtain ⟨T⟩ := hLimit hCont hNeck hTree C A hData hFib E X M n σ γm γp D hD hBalls hEF hLF x S
    hNoConc
  obtain ⟨U⟩ := hCap hCapGeom C A hData hFib E X M n σ γm γp D hD hBalls x S T
  have hgraph : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves S.r)
        ((S.rep (T.ψ m)).1.2.toData.wholeGraph D (S.L (T.ψ m)))
        (U.toTrajectory.toData.wholeGraph D T.L_lim) ε := by
    intro ε hε
    rw [U.wholeGraph_eq]
    exact T.graph_tendsto ε hε
  have hstable : HasStableComponent U.toTrajectory.tree U.toTrajectory.line
      U.toTrajectory.building.map := by
    change HasStableComponent T.limit.tree T.limit.line U.building.map
    rw [U.map_eq]
    exact T.hasStable
  obtain ⟨b, r', L', hL', hconv⟩ :=
    hStab hCont hTree C A hData hFib E X M n σ γm γp D hD hBalls x S T.ψ T.ψmono T.k
      U.toTrajectory T.L_lim T.L_lim_rigid T.base_eq hstable hgraph
  refine ⟨b, r', L', hL', ?_⟩
  intro ε hε N
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hconv ε hε)
  let m₀ := max M₀ N
  have hle : N ≤ S.idx (T.ψ m₀) := by
    have h1 : m₀ ≤ T.ψ m₀ := T.ψmono.id_le m₀
    have h2 : T.ψ m₀ ≤ S.idx (T.ψ m₀) := S.mono.id_le (T.ψ m₀)
    exact le_trans (le_max_right M₀ N) (le_trans h1 h2)
  exact ⟨S.idx (T.ψ m₀), hle, hM₀ m₀ (le_max_left M₀ N)⟩

end ScratchTrajCompactSplit
end

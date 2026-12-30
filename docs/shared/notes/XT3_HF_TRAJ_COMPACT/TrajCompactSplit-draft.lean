import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Specs.Full.GW.GromovAnalysis

/-!
# Flat 6-child split contract for `XT3_HF_TRAJ_COMPACT` (`GromovCompactnessStep`)

Pardon, arXiv:1309.2370v6, Definition 10.2.3(iv), §9.1 (p. 95), Appendices B.9, C.9, B.11, C.11,
and §C.13.1; see also McDuff–Salamon (2nd ed.), Ch. 4–5 and Salamon, *Lectures on Floer Homology*,
§1.5.

Because Pardon treats Gromov compactness of stable Floer trajectories as standard ("well known"),
this split formalizes the complete analytic bridge cleanly into six mutually independent (`dependsOn
= []`) flat `PROOF` obligations threaded along a **single sequence** `x : ℕ → FloerModuli σ γm γp`
and a **single canonical** `(C, A, D)` (`Genus0DMData C A`, `GW.ContinuousFibres C`, `D.curves = C`,
`BallsPresentGromov D`), using ONLY the genuine input hypotheses of `GromovCompactnessStep` (never
assuming `Genus0TopologyUniqueStep`, `T2Space`, or external energy bounds):

1. `TrajCompactEnergyStep` (`XT3_HF_TRAJ_COMPACT_ENERGY`):
   Action-energy identity & uniform total energy bound `Emax`, uniform bubble-sphere energy gap
   over `Δⁿ`, uniform non-trivial autonomous cylinder energy gap at vertices `v`, and uniform
   combinatorial bounds `(Kmax, Bmax)` on `k` and `nBranch` for stable trajectories.
2. `TrajCompactLocalStep` (`XT3_HF_TRAJ_COMPACT_LOCAL`):
   Uniform perturbed/rescaled mean-value inequality (including the inhomogeneous `+ r^2` term),
   local uniform (`C⁰_loc`) + local energy compactness to a smooth rescaled Floer limit, long
   bubble-neck oscillation bound (at small physical scale `r * ρ₂ ≤ r₀`), and long-neck
   (`a + T < b - T`) breaking-cylinder uncapped-orbit closeness + half-line uniform asymptotics
   (via `RevisedNeckAnalysis` + `σ.flow` nondegeneracy).
3. `TrajCompactMarksNoLossStep` (`XT3_HF_TRAJ_COMPACT_MARKS_NOLOSS`):
   Domain stabilization in `C.curves 0 (2 + r)` and iterative auxiliary marking eliminating
   concentration of `floerActivityOn = floerEnergyOn + morseVariationOn` (capturing both Floer
   bubbling/breaking and pure zero-Floer-energy Morse breaking such as `X = PUnit, n ≥ 2`), with
   per-term representative choice in `FloerModuli σ γm γp`.
4. `TrajCompactLimitStep` (`XT3_HF_TRAJ_COMPACT_LIMIT`):
   Neck equicontinuity and extraction of a limit `UncappedFloerTrajectory` (with genuine
   `FloerCylinderTree`, `FloerMorsePath`, uncapped periodic orbits matching `γm.loop, γp.loop`,
   literal `FloerEquation`, `HasStableComponent` visibility, and `wholeGraph` Hausdorff convergence
   in `GraphSpace X n × DM.PointedClasses 0 (2 + r)`).
5. `TrajCompactCapHomologyStep` (`XT3_HF_TRAJ_COMPACT_CAP_HOMOLOGY`):
   Lifting the uncapped limit of a sequence of capped stable trajectories to genuine capped
   intermediate orbits `γ₀ = γm, ..., γ_k = γp` satisfying `AN.FloerSmoothBuilding.homology`.
6. `TrajCompactStabilizeStep` (`XT3_HF_TRAJ_COMPACT_STABILIZE`):
   Contracting unstable constant bubble spheres and trivial constant-Morse cylinders of a solved
   limit (having `HasStableComponent`) to obtain a genuine `StableTrajectory σ γm γp` with rigid
   auxiliary marking `L` and eventual convergence in `floerBall D b L ε`.

The parent reduction (`TrajCompact/CountableSubcover.lean` + `TrajCompact/Basic.lean`) proves
`@CompactSpace _ (gromovTopology D)` unconditionally from the sequential cluster-point property
via `TopologicalSpace.NonemptyCompacts` separability on the compact metric space
`GraphSpace X n × DM.PointedClasses 0 (2 + r)` (Lindelöf countable subcover) and `BallsPresentGromov`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Full.HF.TrajCompactSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit

/-! ### Energy and Morse-variation activity measures on Floer trajectories -/

section Activity

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- The tame almost complex structure `J^σ(p)` packaged as a `GW.TameJ M` at any simplex point
`p : AN.FloerSimplex n`. -/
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

/-- Main-cylinder Floer energy of piece `i` restricted to a subset `S` of the normalization. -/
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

/-- Symplectic energy of a bubble branch `c` restricted to `S`, evaluated at the constant simplex
point `ℓ_i(s_c)` of its attachment coordinate. -/
noncomputable def bubbleBranchEnergyOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (c : a.tree.Branch) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  let i := a.tree.pieceOf c
  let p := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
  GW.surfaceEnergy (tameJAt σ p) AN.riemannSphereSurface
    (a.building.map i c) {x : AN.RiemannSphere | (c, x) ∈ S}

/-- Total Floer + bubble energy of a trajectory restricted to a subset `S` of its normalization. -/
noncomputable def floerEnergyOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  (∑ i : Fin k, mainPieceFloerEnergyOn σ a i S) +
    ∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      bubbleBranchEnergyOn σ a c S

/-- Total Floer + bubble energy over the entire domain. -/
noncomputable def floerTotalEnergy (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) : ℝ≥0∞ :=
  floerEnergyOn σ a Set.univ

/-- Sum of nonnegative coordinate Morse velocities `∑_j π sin(π x_j)` along a Morse path. -/
noncomputable def morseVelocityNorm (ℓ : ℝ → AN.FloerSimplex n) (s : ℝ) : ℝ :=
  ∑ j : Fin n, AN.FloerSimplex.velocity (ℓ s).val j

/-- Morse-path variation distributed uniformly over `t ∈ [0, 2π)` on main cylinders restricted to `S`.
Over `S = Set.univ` this equals `n`, and any Morse breaking concentrates variation `≥ 1`, ensuring
pure Morse breaking at zero Floer energy (e.g. `X = PUnit, n ≥ 2`) is detected by no-concentration. -/
noncomputable def morseVariationOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  ∑ i : Fin k,
    let dom : Set (ℝ × ℝ) :=
      {q | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ S}
    ∫⁻ q in dom, ENNReal.ofReal ((1 / (2 * Real.pi)) * morseVelocityNorm (a.line.line i) q.2)

/-- Combined Floer-energy and Morse-variation activity on a subset `S` of the normalization. -/
noncomputable def floerActivityOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (S : Set a.tree.Preimage) : ℝ≥0∞ :=
  floerEnergyOn σ a S + morseVariationOn σ a S

end Activity

/-! ### Uncapped periodic orbits and rescaled local Floer equations -/

section LocalAndUncapped

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- A smooth 1-periodic orbit of `σ.hamiltonian (vertex v)` without a chosen cap (essential for
purely local breaking-neck estimates, which cannot rule out non-contractible orbits on e.g. `T²`). -/
structure UncappedOrbit (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) where
  loop : AN.FloerTime → X
  smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => loop (t : AN.FloerTime))
  ode : ∀ t, AN.IsFloerSolutionAt M.symp (σ.hamiltonian (AN.FloerSimplex.vertex v))
    (fun s : ℝ => loop (s : AN.FloerTime)) t

/-- Angular-coordinate presentation `t ↦ γ(t / 2π)` of an uncapped orbit. -/
noncomputable def UncappedOrbit.angleLoop {σ : AN.FloerHamiltonianSimplex M.symp n}
    {v : Fin (n + 1)} (γ : UncappedOrbit σ v) : AN.AngleCircle → X :=
  fun t => γ.loop (AN.unitCircleToAngle.symm t)

/-- A smooth Morse path rescaled by `r ∈ [0, 1]`: `x ↦ ℓ(x)` solving `ℓ'_j = r · velocity(ℓ)_j`.
The smoothness order `⊤` (`ContDiff ℝ ⊤`) matches upstream `AN.FloerMorsePath.smooth`
(`MorseSimplex.lean:163`). -/
noncomputable def IsRescaledMorsePath (r : ℝ) (ℓ : ℝ → AN.FloerSimplex n) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ ContDiff ℝ ⊤ (fun s => (ℓ s).val) ∧
    ∀ (s : ℝ) (j : Fin n), HasDerivAt (fun s' => (ℓ s').val j)
      (r * AN.FloerSimplex.velocity (ℓ s).val j) s

/-- Rescaled/perturbed Floer equation on an open subset `U ⊆ ℂ` (`w = s + i t`):
at `r = 1, t₀ = 0` this is the literal cylinder Floer equation; at `r = 0` it is the
`J^σ(ℓ(s))`-holomorphic curve equation for bubble rescalings. -/
noncomputable def IsRescaledFloerOn (σ : AN.FloerHamiltonianSimplex M.symp n)
    (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (U : Set ℂ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u U ∧
    ∀ w ∈ U,
      (σ.almostComplex (ℓ w.re)).endo (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)) +
        (r / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (ℓ w.re) y (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (u w) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I

/-- Energy density of a rescaled Floer map at `w = s + i t`. -/
noncomputable def rescaledFloerDensity (σ : AN.FloerHamiltonianSimplex M.symp n)
    (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (w : ℂ) : ℝ :=
  let x := u w
  let J := (σ.almostComplex (ℓ w.re)).endo x
  let vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
  let vt := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I -
    (r / (2 * Real.pi)) • AN.hamiltonianField M.symp
      (fun y => σ.hamiltonian (ℓ w.re) y (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)) x
  (M.symp.omega x vs (J vs) + M.symp.omega x vt (J vt)) / 2

/-- Local energy of a rescaled Floer map over a subset `V ⊆ ℂ`. -/
noncomputable def rescaledFloerEnergy (σ : AN.FloerHamiltonianSimplex M.symp n)
    (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (V : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ w in V, ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u w)

/-- Literal Floer equation for an uncapped map family `map` on a cylinder tree `T` and Morse path `p`. -/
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

/-- An uncapped solved Floer trajectory matching the endpoint loops `γm.loop, γp.loop` (carrying
every analytic field of `FloerTrajectory` except the intermediate caps and `homology`). -/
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

/-- Non-triviality / visibility predicate: the trajectory has at least one stable geometric feature
(a non-constant Morse segment, a non-trivial `s`-varying main cylinder, or a non-constant bubble
sphere), guaranteeing that contracting unstable components produces a valid `k ≥ 1` stable
trajectory even when `n = 0` and `γm = γp`. -/
noncomputable def HasStableComponent {k : ℕ} (T : AN.FloerCylinderTree k)
    (p : AN.FloerMorsePath n k) (map : Fin k → T.Branch → AN.RiemannSphere → X) : Prop :=
  (∃ i : Fin k, p.vertex i.castSucc < p.vertex i.succ) ∨
  (∃ (i : Fin k) (t : AN.AngleCircle) (s₁ s₂ : ℝ),
    T.mainCylinderMap map i (t, s₁) ≠ T.mainCylinderMap map i (t, s₂)) ∨
  (∃ (i : Fin k) (c : T.Branch), T.pieceOf c = i ∧ c ≠ T.main i ∧
    ∃ x y : AN.RiemannSphere, map i c x ≠ map i c y)

/-- Whole-curve compactified graph of an uncapped Floer trajectory, matching
`FloerTrajectoryData.wholeGraph` identically once caps are attached. -/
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

end LocalAndUncapped

/-! ### Stage-by-stage witness bundles -/

section StageBundles

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Stage 1 bundle: global energy bound, bubble & autonomous-cylinder energy quanta, and uniform
combinatorial bounds for stable trajectories in `FloerModuli σ γm γp`. -/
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

/-- Stage 2 bundle: local analytic estimates for perturbed/rescaled Floer equations over `σ`. -/
structure FloerLocalFacts (σ : AN.FloerHamiltonianSimplex M.symp n) : Prop where
  /-- Uniform perturbed mean-value inequality (with inhomogeneous `+ r ^ 2` term). -/
  meanValue : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ), IsRescaledMorsePath r ℓ →
    ∀ (u : ℂ → X) (z : ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      IsRescaledFloerOn σ ℓ t₀ r u (Metric.ball z ρ) →
      rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ) ≤ ENNReal.ofReal δ →
      rescaledFloerDensity σ ℓ t₀ r u z ≤
        C * ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2 + r ^ 2)
  /-- Local uniform (`C⁰_loc`) and local energy compactness to a smooth rescaled Floer solution
  for sequences of rescaled Floer maps with bounded energy density and converging Morse paths. -/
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
  /-- Long small-energy bubble-neck oscillation bound (requiring small physical scale `r * ρ₂ ≤ r₀`). -/
  bubbleNeck : ∃ δ : ℝ, 0 < δ ∧ ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
    ∃ T r₀ : ℝ, 0 < T ∧ 0 < r₀ ∧
      ∀ (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ), IsRescaledMorsePath r ℓ → r ≤ r₀ →
      ∀ (u : ℂ → X) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → r * ρ₂ ≤ r₀ →
        IsRescaledFloerOn σ ℓ t₀ r u {z | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} →
        rescaledFloerEnergy σ ℓ t₀ r u {z | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} ≤ ENNReal.ofReal δ →
        ∀ z w : ℂ, Real.exp T * ρ₁ < ‖z‖ → ‖z‖ < Real.exp (-T) * ρ₂ →
          Real.exp T * ρ₁ < ‖w‖ → ‖w‖ < Real.exp (-T) * ρ₂ → (u z, u w) ∈ N
  /-- Breaking-cylinder small-energy uncapped-orbit closeness near each vertex `v` and half-line
  uniform asymptotic convergence of finite-energy Floer cylinders. -/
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

/-- Stage 3 bundle: a marked subsequence of `x : ℕ → FloerModuli σ γm γp` (with per-term
representatives `rep m` in the quotient!) whose marked genus-0 domains converge in
`D.curves.curves 0 (2 + r)` to a rigid limit curve `C_lim`. -/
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

/-- Combined Floer-energy + Morse-variation no-concentration along a marked subsequence `S`. -/
noncomputable def FloerMarkedSeq.NoConcentration {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    (S : FloerMarkedSeq D x) : Prop :=
  letI := D.curves.points 0 (2 + S.r)
  ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
    ∀ z : DM.PointedClasses 0 (2 + S.r),
      floerActivityOn σ (S.rep m).1.2.toData
        {q : (S.rep m).1.2.tree.Preimage | dist ((S.L m).point q) z < δ} ≤ η

/-- Stage 4 bundle: an uncapped solved limit extracted along a further subsequence `ψ` of `S`,
with rigid presentation matching `S.C_lim`, `HasStableComponent` visibility, and `wholeGraph`
Hausdorff convergence in `GraphSpace X n × DM.PointedClasses 0 (2 + S.r)`. -/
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

/-- Stage 5 bundle: a genuine capped `AN.FloerSmoothBuilding` on the exact same tree, Morse path,
and map family as `T.limit` (with matching orbit loops), yielding a solved `FloerTrajectory` with
identical `wholeGraph`. -/
structure CappedLimitLift {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} (T : FloerLimitData S) where
  building : AN.FloerSmoothBuilding σ T.limit.tree T.limit.line γm γp
  map_eq : building.map = T.limit.map
  orbit_loop_eq : ∀ j, (building.orbit j).loop = (T.limit.orbit j).loop

/-- Assemble a `CappedLimitLift` into a genuine solved (possibly unstable) `FloerTrajectory`. -/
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

end StageBundles

/-! ### The six flat child obligations (`dependsOn = []`) -/

/-- Child 1 (`XT3_HF_TRAJ_COMPACT_ENERGY`): action-energy bound, bubble & cylinder energy gaps,
and combinatorial bounds for stable trajectories. -/
noncomputable def TrajCompactEnergyStep : Prop :=
  ContinuationAll →
  CappedGeometryAll →
  RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
    FloerEnergyFacts σ γm γp

/-- Child 2 (`XT3_HF_TRAJ_COMPACT_LOCAL`): uniform perturbed mean-value inequality, local uniform
(`C⁰_loc`) + local energy compactness to a smooth limit, bubble-neck oscillation bound, and
long-neck breaking-cylinder orbit control. -/
noncomputable def TrajCompactLocalStep : Prop :=
  ContinuationAll →
  RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
    FloerLocalFacts σ

/-- Child 3 (`XT3_HF_TRAJ_COMPACT_MARKS_NOLOSS`): genus-0 DM domain stabilization and iterative
auxiliary marking eliminating combined Floer-energy + Morse-variation concentration. -/
noncomputable def TrajCompactMarksNoLossStep : Prop :=
  ContinuationAll →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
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

/-- Child 4 (`XT3_HF_TRAJ_COMPACT_LIMIT`): neck equicontinuity, uncapped solved limit extraction,
non-triviality/visibility, and `wholeGraph` Hausdorff convergence. -/
noncomputable def TrajCompactLimitStep : Prop :=
  ContinuationAll →
  RevisedNeckAnalysis →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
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

/-- Child 5 (`XT3_HF_TRAJ_COMPACT_CAP_HOMOLOGY`): lifting an uncapped whole-graph limit of capped
stable trajectories to genuine capped intermediate orbits satisfying `FloerSmoothBuilding.homology`. -/
noncomputable def TrajCompactCapHomologyStep : Prop :=
  CappedGeometryAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x) (T : FloerLimitData S),
        Nonempty (CappedLimitLift T)

/-- Child 6 (`XT3_HF_TRAJ_COMPACT_STABILIZE`): contracting unstable constant bubble spheres and
trivial constant-Morse cylinders of a solved limit (with `HasStableComponent`) to a genuine
`StableTrajectory` with rigid auxiliary marking and `floerBall` convergence. -/
noncomputable def TrajCompactStabilizeStep : Prop :=
  ContinuationAll →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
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

end ImplicitAtlas.Full.HF.TrajCompactSplit
end

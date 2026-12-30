import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit

/-!
# Flat 5-child split contract for `XT3_HF_TRAJ_COMPACT_LIMIT` (`TrajCompactLimitStep`)

Pardon, arXiv:1309.2370v6, §§9.1, B.9, C.9, B.11, C.11, and §C.13.1; McDuff–Salamon (2nd ed.),
Ch. 4–5; Salamon, *Lectures on Floer Homology*, §1.5.

Decomposes `ImplicitAtlas.Full.HF.TrajCompactSplit.TrajCompactLimitStep` into five mutually
independent (`dependsOn = []`) flat `PROOF` obligations threaded along a **single sequence**
`S : FloerMarkedSeq D x` and a **single canonical** `(C, A, D)` (`Genus0DMData C A`,
`GW.ContinuousFibres C`, `D.curves = C`):

1. `TrajCompactLimitDomainStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN`):
   Genus-0 dual-tree decomposition and uniformization of `S.C_lim`, continuous cross-ratio
   cylinder-coordinate maps `PointedClasses 0 (2 + S.r) → AN.RiemannSphere` via `Genus0DMData`,
   construction of the limit `AN.FloerCylinderTree k` and rigid `L_lim : FloerAuxMarks tree S.r`
   matching `S.C_lim`, together with piece-wise `(t, s - sShift)` convergence on punctured pieces
   and divergence at ends/breaking nodes (`FloerDomainLimit S`).
2. `TrajCompactLimitGraphTargetStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_GRAPH_TARGET`):
   Pure target geometry (independent of `S, C, A, D`): constructs a fixed closed symplectic
   product manifold `(M_big, J_big)` (e.g. `X × T² × T^{2n}` using the everywhere-monotone
   surjection `x_j(θ) = ∏_{k ≥ j} sin²(θ_k)` into `AN.floerSimplex n` and the global smooth Morse
   flow `Φ_{ψ(s)}`) lifting local Floer trajectories to `J_big`-holomorphic maps with two-sided
   energy bounds and recovery of the literal `FloerEquation` (`FloerGraphTarget σ`).
3. `TrajCompactLimitMorseStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_MORSE`):
   Broken Morse flow-line limit extraction (`AN.FloerMorsePath n Dom.k`) from `ContinuationAll`
   and `morseVariationOn` no-concentration along `Dom : FloerDomainLimit S`, proving vertex
   matching `0 = v₀⁻ ≤ v₀⁺ = v₁⁻ ≤ ... = n` and simplex convergence at punctured points and
   marked/breaking points (`FloerMorseLimit S Dom`).
4. `TrajCompactLimitInteriorStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_INTERIOR`):
   Interior and bubble-neck equicontinuity via `CurvePatch` normal forms and
   `GW.GromovLocal.Basic.proved GT.M_big GT.J_big`, extraction of the smooth solved interior limit
   map (with removable singularities across all bubble nodes on both main and bubble branches),
   finite cylinder energy, and `HasStableComponent` visibility (`FloerInteriorLimit S Dom ML`).
5. `TrajCompactLimitBreakingStep` (`XT3_HF_TRAJ_COMPACT_LIMIT_BREAKING`):
   Breaking-neck uncapped orbit asymptotics and orbit matching across breaking nodes and ends
   via `FloerLocalFacts.breakingNeck` (and `FloerEnergyFacts.bubbleGap` for constant bubble trees
   in necks), breaking-neck oscillation control, and `wholeGraph` Hausdorff convergence yielding
   `Nonempty (FloerLimitData S)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter

namespace ImplicitAtlas.Full.HF.TrajCompactLimitSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit

/-! ### Stage-by-stage witness bundles -/

section StageBundles

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Stage 1 bundle: limit `FloerCylinderTree`, rigid auxiliary marking `L_lim` matching `S.C_lim`,
and piece-wise cylinder coordinate convergence / breaking-node divergence along a subsequence `ψ₁`. -/
structure FloerDomainLimit {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    (S : FloerMarkedSeq D x) where
  ψ₁ : ℕ → ℕ
  ψ₁_mono : StrictMono ψ₁
  k : ℕ
  tree : AN.FloerCylinderTree k
  L_lim : FloerAuxMarks tree S.r
  L_lim_rigid : L_lim.Rigid
  base_eq : DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) L_lim.markedCurve =
    DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) S.C_lim
  pieceIdx : ∀ m : ℕ, Fin k → Fin (S.rep (ψ₁ m)).1.1
  pieceIdx_mono : ∀ m : ℕ, Monotone (pieceIdx m)
  pieceIdx_surj : ∀ᶠ m in atTop, Function.Surjective (pieceIdx m)
  sShift : ℕ → Fin k → ℝ
  /-- Punctured points converging in the universal curve to a punctured point `q₀` of piece `i`
  eventually lie on piece `pieceIdx · i` and have cylinder coordinates `(t, s - sShift · i)`
  converging to `tree.cylinder i q₀.1 q₀.2`. -/
  punctured_tendsto :
    letI := D.curves.points 0 (2 + S.r)
    ∀ (i : Fin k) (q₀ : tree.Preimage), q₀ ∈ tree.puncturedNorm i →
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ (φ m))).1.2.tree.main
          (S.rep (ψ₁ (φ m))).1.2.tree.negEnd (S.rep (ψ₁ (φ m))).1.2.tree.posEnd
          ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1) →
        Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop (𝓝 (L_lim.point q₀)) →
        (∀ᶠ m in atTop, (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) i) ∧
        Tendsto (fun m => ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
          ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).1)
          atTop (𝓝 (tree.cylinder i q₀.1 q₀.2).1) ∧
        Tendsto (fun m => ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
          ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 - sShift (φ m) i)
          atTop (𝓝 (tree.cylinder i q₀.1 q₀.2).2)
  /-- Points converging to a non-nodal punctured point of `tree.main i` eventually lie on the
  main branch `main (pieceIdx · i)` of `S.rep (ψ₁ ·)`. -/
  main_branch_eventually :
    letI := D.curves.points 0 (2 + S.r)
    ∀ (i : Fin k) (x₀ : AN.RiemannSphere),
      x₀ ≠ tree.negEnd i → x₀ ≠ tree.posEnd i →
      (∀ (nd : Fin tree.nBubble) (s : Fin 2), (tree.main i, x₀) ≠ tree.bubbleNode nd s) →
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
        Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop
          (𝓝 (L_lim.point (tree.main i, x₀))) →
        ∀ᶠ m in atTop,
          (q m).1 = (S.rep (ψ₁ (φ m))).1.2.tree.main (pieceIdx (φ m) i)
  /-- Points converging to the negative end `negPoint 0` eventually have piece index `≤ pieceIdx · 0`,
  and wherever their piece equals `pieceIdx · 0`, their shifted `s`-coordinate diverges to `-∞`. -/
  negEnd_tendsto :
    letI := D.curves.points 0 (2 + S.r)
    let i0 : Fin k := ⟨0, by have := tree.one_le; omega⟩
    ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
    ∀ (q : ∀ m : ℕ, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
      (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ (φ m))).1.2.tree.main
        (S.rep (ψ₁ (φ m))).1.2.tree.negEnd (S.rep (ψ₁ (φ m))).1.2.tree.posEnd
        ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1) →
      Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop
        (𝓝 (L_lim.point (tree.negPoint i0))) →
      (∀ᶠ m in atTop, (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 ≤ pieceIdx (φ m) i0) ∧
      ∀ R : ℝ, ∀ᶠ m in atTop,
        (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) i0 →
          ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
            ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
            sShift (φ m) i0 < R
  /-- Points converging to the positive end `posPoint (k-1)` eventually have piece index
  `≥ pieceIdx · (k-1)`, and wherever their piece equals `pieceIdx · (k-1)`, their shifted
  `s`-coordinate diverges to `+∞`. -/
  posEnd_tendsto :
    letI := D.curves.points 0 (2 + S.r)
    let ilast : Fin k := ⟨k - 1, by have := tree.one_le; omega⟩
    ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
    ∀ (q : ∀ m : ℕ, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
      (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ (φ m))).1.2.tree.main
        (S.rep (ψ₁ (φ m))).1.2.tree.negEnd (S.rep (ψ₁ (φ m))).1.2.tree.posEnd
        ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1) →
      Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop
        (𝓝 (L_lim.point (tree.posPoint ilast))) →
      (∀ᶠ m in atTop, pieceIdx (φ m) ilast ≤ (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) ∧
      ∀ R : ℝ, ∀ᶠ m in atTop,
        (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) ilast →
          R < ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
            ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
            sShift (φ m) ilast
  /-- Points converging to an interior breaking node `posPoint i` (`i + 1 < k`) eventually lie
  between `pieceIdx · i` and `pieceIdx · (i+1)`, with `s - sShift · i → +∞` on the left piece
  and `s - sShift · (i+1) → -∞` on the right piece. -/
  breakingNode_tendsto :
    letI := D.curves.points 0 (2 + S.r)
    ∀ (i : Fin k) (hi : i.val + 1 < k),
      let j : Fin k := ⟨i.val + 1, hi⟩
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (ψ₁ (φ m))).1.2.tree.Preimage),
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ (φ m))).1.2.tree.main
          (S.rep (ψ₁ (φ m))).1.2.tree.negEnd (S.rep (ψ₁ (φ m))).1.2.tree.posEnd
          ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1) →
        Tendsto (fun m => (S.L (ψ₁ (φ m))).point (q m)) atTop
          (𝓝 (L_lim.point (tree.posPoint i))) →
        (∀ᶠ m in atTop,
          pieceIdx (φ m) i ≤ (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 ∧
          (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 ≤ pieceIdx (φ m) j) ∧
        (∀ R : ℝ, ∀ᶠ m in atTop,
          (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) i →
            R < ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
              ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
              sShift (φ m) i) ∧
        (∀ R : ℝ, ∀ᶠ m in atTop,
          (S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1 = pieceIdx (φ m) j →
            ((S.rep (ψ₁ (φ m))).1.2.tree.cylinder
              ((S.rep (ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
              sShift (φ m) j < R)
  /-- Whenever consecutive limit pieces `i` and `i + 1` share the same piece in `S.rep (ψ₁ m)`,
  their `s`-shifts separate to `+∞`. -/
  sShift_gap :
    ∀ (i : Fin k) (hi : i.val + 1 < k) (R : ℝ),
      let j : Fin k := ⟨i.val + 1, hi⟩
      ∀ᶠ m in atTop, pieceIdx m i = pieceIdx m j → R < sShift m j - sShift m i
  /-- Every punctured point of the limit tree is approximated in the universal curve by punctured
  points of `S.rep (ψ₁ m)`. -/
  exists_approx :
    letI := D.curves.points 0 (2 + S.r)
    ∀ (i : Fin k) (q₀ : tree.Preimage), q₀ ∈ tree.puncturedNorm i →
      ∃ q : ∀ m : ℕ, (S.rep (ψ₁ m)).1.2.tree.Preimage,
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (ψ₁ m)).1.2.tree.main
          (S.rep (ψ₁ m)).1.2.tree.negEnd (S.rep (ψ₁ m)).1.2.tree.posEnd
          ((S.rep (ψ₁ m)).1.2.tree.pieceOf (q m).1) (q m).1) ∧
        Tendsto (fun m => (S.L (ψ₁ m)).point (q m)) atTop (𝓝 (L_lim.point q₀))

/-- Stage 2 bundle (pure target geometry, independent of `S, C, A, D`): a fixed closed symplectic
target `(M_big, J_big)` lifting local Floer trajectories (for arbitrary Morse initial parameters
`θ ∈ T_param`) to genuine `J_big`-holomorphic curves with two-sided energy comparison and literal
`FloerEquation` recovery. -/
structure FloerGraphTarget (σ : AN.FloerHamiltonianSimplex M.symp n) where
  E_big : Type
  [normE : NormedAddCommGroup E_big]
  [spaceE : NormedSpace ℝ E_big]
  [fdE : FiniteDimensional ℝ E_big]
  X_big : Type
  [topX : TopologicalSpace X_big]
  [chartX : ChartedSpace E_big X_big]
  M_big : GW.ClosedSymplectic E_big X_big
  J_big : GW.TameJ M_big
  T_param : Type
  [topP : TopologicalSpace T_param]
  [compactP : CompactSpace T_param]
  [t2P : T2Space T_param]
  paramMap : T_param → AN.FloerSimplex n
  paramMap_cont : Continuous paramMap
  paramMap_surj : Function.Surjective paramMap
  mkPoint : X → AN.AngleCircle → ℝ → T_param → X_big
  mkPoint_cont : Continuous (fun q : X × AN.AngleCircle × ℝ × T_param =>
    mkPoint q.1 q.2.1 q.2.2.1 q.2.2.2)
  projX : X_big → X
  projX_smooth : ContMDiff 𝓘(ℝ, E_big) 𝓘(ℝ, E) ∞ projX
  projX_mkPoint : ∀ x t s θ, projX (mkPoint x t s θ) = x
  projAngle : X_big → AN.AngleCircle
  projAngle_cont : Continuous projAngle
  projAngle_mkPoint : ∀ x t s θ, projAngle (mkPoint x t s θ) = t
  projParam : X_big → T_param
  projParam_cont : Continuous projParam
  projParam_mkPoint : ∀ x t s θ, projParam (mkPoint x t s θ) = θ
  mkPoint_inj : ∀ x₁ x₂ t₁ t₂ s₁ s₂ θ₁ θ₂,
    |s₁| < 1 → |s₂| < 1 →
    mkPoint x₁ t₁ s₁ θ₁ = mkPoint x₂ t₂ s₂ θ₂ →
    x₁ = x₂ ∧ t₁ = t₂ ∧ s₁ = s₂ ∧ θ₁ = θ₂
  C_upper : ℝ
  C_upper_pos : 0 < C_upper
  C_lower : ℝ
  C_lower_pos : 0 < C_lower
  /-- Any holomorphic chart into a solved Floer trajectory with `|s - s₀| < 1` lifts to a
  `J_big`-holomorphic map whose `J_big`-energy bounds and is bounded by `floerEnergyOn` (up to
  the `T²`-area term on main branches). -/
  holomorphic_and_energy :
    ∀ {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}
      (a : FloerTrajectory σ γm γp k) (i : Fin k) (s₀ : ℝ) (θ : T_param),
      paramMap θ = a.line.line i s₀ →
      ∀ (c : a.tree.Branch), a.tree.pieceOf c = i →
      ∀ (U : Set ℂ), IsOpen U → ∀ (φ : ℂ → AN.RiemannSphere),
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U →
      Set.InjOn φ U →
      (∀ z ∈ U, φ z ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c) →
      (∀ z ∈ U, |(a.tree.cylinder i c (φ z)).2 - s₀| < 1) →
      let v : ℂ → X_big := fun z =>
        mkPoint (a.building.map i c (φ z)) (a.tree.cylinder i c (φ z)).1
          ((a.tree.cylinder i c (φ z)).2 - s₀) θ
      GW.HolomorphicOn J_big v U ∧
      (∀ (K : Set ℂ), MeasurableSet K → K ⊆ U →
        floerEnergyOn σ a.toData ((fun x => (c, x)) '' (φ '' K)) ≤
          ENNReal.ofReal C_lower * GW.localEnergy J_big v K) ∧
      (∀ (t_star : AN.AngleCircle) (s_star ε : ℝ), 0 < ε → ε < 1 / 2 →
        (c = a.tree.main i → ∀ z ∈ U,
          dist (a.tree.cylinder i c (φ z)).1 t_star < ε ∧
          |(a.tree.cylinder i c (φ z)).2 - s_star| < ε) →
        GW.localEnergy J_big v U ≤
          ENNReal.ofReal C_upper *
            (floerEnergyOn σ a.toData ((fun x => (c, x)) '' (φ '' U)) +
              ENNReal.ofReal ((2 * ε) ^ 2)))
  /-- Recovery of smoothness and the literal `FloerEquation` on an open set `W ⊆ cylinderDomain`
  from local `J_big`-holomorphy of the lifted graph map. -/
  floerEq_of_holomorphic :
    ∀ {k : ℕ} (T : AN.FloerCylinderTree k) (p : AN.FloerMorsePath n k)
      (i : Fin k) (c : T.Branch), T.pieceOf c = i →
      ∀ (s₀ : ℝ) (θ : T_param), paramMap θ = p.line i s₀ →
      ∀ (W : Set AN.RiemannSphere), IsOpen W →
      W ⊆ AN.cylinderDomain T.main T.negEnd T.posEnd i c →
      (∀ x ∈ W, |(T.cylinder i c x).2 - s₀| < 1) →
      ∀ (u : AN.RiemannSphere → X),
      let lift : AN.RiemannSphere → X_big := fun x =>
        mkPoint (u x) (T.cylinder i c x).1 ((T.cylinder i c x).2 - s₀) θ
      (∀ x ∈ W, ∃ U : Set ℂ, IsOpen U ∧ chartAt ℂ x x ∈ U ∧
        U ⊆ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm '' U ⊆ W ∧
        GW.HolomorphicOn J_big (lift ∘ (chartAt ℂ x).symm) U) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u W ∧
      ∀ x ∈ W, ∀ w : ℂ,
        floerJ σ (p.line i (T.cylinder i c x).2)
          (AN.unitCircleToAngle.symm (T.cylinder i c x).1) (u x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x w, cylinderDifferential T i c x w) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u x (Complex.I * w),
          cylinderDifferential T i c x (Complex.I * w))
  /-- On a bubble branch (`c ≠ T.main i`), the `J_big`-energy of the lifted map equals the
  ordinary `tameJAt` energy of `u ∘ φ`. -/
  bubble_energy_eq :
    ∀ {k : ℕ} (T : AN.FloerCylinderTree k) (p : AN.FloerMorsePath n k)
      (i : Fin k) (c : T.Branch), T.pieceOf c = i → c ≠ T.main i →
      ∀ (s₀ : ℝ) (θ : T_param), paramMap θ = p.line i s₀ →
      ∀ (U : Set ℂ), IsOpen U → ∀ (φ : ℂ → AN.RiemannSphere),
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ U →
      (∀ z ∈ U, |(T.cylinder i c (φ z)).2 - s₀| < 1) →
      ∀ (u : AN.RiemannSphere → X) (K : Set ℂ), K ⊆ U →
      let v : ℂ → X_big := fun z =>
        mkPoint (u (φ z)) (T.cylinder i c (φ z)).1 ((T.cylinder i c (φ z)).2 - s₀) θ
      GW.localEnergy J_big v K =
        GW.localEnergy (tameJAt σ (p.line i (T.cylinder i c (default : AN.RiemannSphere)).2))
          (u ∘ φ) K

attribute [instance]
  FloerGraphTarget.normE FloerGraphTarget.spaceE FloerGraphTarget.fdE
  FloerGraphTarget.topX FloerGraphTarget.chartX
  FloerGraphTarget.topP FloerGraphTarget.compactP FloerGraphTarget.t2P

/-- Stage 3 bundle: broken Morse flow-line limit `AN.FloerMorsePath n Dom.k` along a further
subsequence `ψ₂` of `Dom.ψ₁`, with compact convergence of shifted Morse paths and vertex limits
at all marked/breaking points. -/
structure FloerMorseLimit {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    (S : FloerMarkedSeq D x) (Dom : FloerDomainLimit S) where
  ψ₂ : ℕ → ℕ
  ψ₂_mono : StrictMono ψ₂
  line : AN.FloerMorsePath n Dom.k
  line_tendsto : ∀ (i : Fin Dom.k) (K : Set ℝ), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m in atTop, ∀ s ∈ K, ∀ j : Fin n,
      |((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) i)
          (s + Dom.sShift (ψ₂ m) i)).val j - (line.line i s).val j| < ε
  punctured_morse_tendsto :
    letI := D.curves.points 0 (2 + S.r)
    ∀ (i : Fin Dom.k) (q₀ : Dom.tree.Preimage), q₀ ∈ Dom.tree.puncturedNorm i →
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.Preimage),
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.main
          (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.negEnd (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.posEnd
          ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1) →
        Tendsto (fun m => (S.L (Dom.ψ₁ (ψ₂ (φ m)))).point (q m)) atTop (𝓝 (Dom.L_lim.point q₀)) →
        Tendsto (fun m =>
          let a := S.rep (Dom.ψ₁ (ψ₂ (φ m)))
          let p := a.1.2.tree.pieceOf (q m).1
          a.1.2.line.line p (a.1.2.tree.cylinder p (q m).1 (q m).2).2)
          atTop (𝓝 (line.line i (Dom.tree.cylinder i q₀.1 q₀.2).2))
  markPoint_morse_tendsto :
    letI := D.curves.points 0 (2 + S.r)
    ∀ (j : Fin (Dom.k + 1)),
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.Preimage),
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.main
          (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.negEnd (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.posEnd
          ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1) →
        Tendsto (fun m => (S.L (Dom.ψ₁ (ψ₂ (φ m)))).point (q m)) atTop
          (𝓝 (GW.intoUniversal Dom.L_lim.markedCurve
            (Dom.L_lim.presentation.curve.symm (Dom.tree.markPoint j)))) →
        Tendsto (fun m =>
          let a := S.rep (Dom.ψ₁ (ψ₂ (φ m)))
          let p := a.1.2.tree.pieceOf (q m).1
          a.1.2.line.line p (a.1.2.tree.cylinder p (q m).1 (q m).2).2)
          atTop (𝓝 (AN.FloerSimplex.vertex (line.vertex j)))

/-- Stage 4 bundle: interior smooth solved limit map on `Dom.tree` and `ML.line` along a further
subsequence `ψ₃` of `ML.ψ₂`, with bubble-node matching, finite cylinder energy,
`HasStableComponent` visibility, and equicontinuous interior value convergence. -/
structure FloerInteriorLimit {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    (S : FloerMarkedSeq D x) (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom) where
  ψ₃ : ℕ → ℕ
  ψ₃_mono : StrictMono ψ₃
  map : Fin Dom.k → Dom.tree.Branch → AN.RiemannSphere → X
  map_smooth : ∀ i c, Dom.tree.pieceOf c = i →
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (map i c)
      (AN.cylinderDomain Dom.tree.main Dom.tree.negEnd Dom.tree.posEnd i c)
  map_node : ∀ nd,
    map (Dom.tree.pieceOf (Dom.tree.bubbleNode nd 0).1)
        (Dom.tree.bubbleNode nd 0).1 (Dom.tree.bubbleNode nd 0).2 =
      map (Dom.tree.pieceOf (Dom.tree.bubbleNode nd 0).1)
        (Dom.tree.bubbleNode nd 1).1 (Dom.tree.bubbleNode nd 1).2
  equation : UncappedFloerEquation σ Dom.tree ML.line map
  finite_energy : ∀ i : Fin Dom.k,
    AN.floerEnergy σ (ML.line.line i)
      (fun q : ℝ × ℝ => Dom.tree.mainCylinderMap map i ((q.1 : AN.AngleCircle), q.2)) < ⊤
  hasStable : HasStableComponent Dom.tree ML.line map
  value_tendsto :
    letI := D.curves.points 0 (2 + S.r)
    ∀ (i : Fin Dom.k) (q₀ : Dom.tree.Preimage), q₀ ∈ Dom.tree.puncturedNorm i →
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (q : ∀ m : ℕ, (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.Preimage),
        (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.main
          (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.negEnd
          (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.posEnd
          ((S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.tree.pieceOf (q m).1) (q m).1) →
        Tendsto (fun m => (S.L (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).point (q m)) atTop
          (𝓝 (Dom.L_lim.point q₀)) →
        Tendsto (fun m => (S.rep (Dom.ψ₁ (ML.ψ₂ (ψ₃ (φ m))))).1.2.building.value (q m))
          atTop (𝓝 (map i q₀.1 q₀.2))

/-! ### Explicit subsequence composition and preservation lemmas -/

/-- Composed subsequence `Dom.ψ₁ ∘ ML.ψ₂` of `S`. -/
noncomputable def FloerMorseLimit.seq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S}
    (ML : FloerMorseLimit S Dom) : ℕ → ℕ :=
  Dom.ψ₁ ∘ ML.ψ₂

omit [FiniteDimensional ℝ E] in
theorem FloerMorseLimit.seq_strictMono {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S}
    (ML : FloerMorseLimit S Dom) : StrictMono ML.seq :=
  Dom.ψ₁_mono.comp ML.ψ₂_mono

/-- Composed subsequence `Dom.ψ₁ ∘ ML.ψ₂ ∘ Int.ψ₃` of `S`. -/
noncomputable def FloerInteriorLimit.seq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}
    (Int : FloerInteriorLimit S Dom ML) : ℕ → ℕ :=
  Dom.ψ₁ ∘ ML.ψ₂ ∘ Int.ψ₃

omit [FiniteDimensional ℝ E] in
theorem FloerInteriorLimit.seq_strictMono {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}
    (Int : FloerInteriorLimit S Dom ML) : StrictMono Int.seq :=
  Dom.ψ₁_mono.comp (ML.ψ₂_mono.comp Int.ψ₃_mono)

omit [FiniteDimensional ℝ E] in
theorem FloerDomainLimit.exists_approx_of_subseq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} (Dom : FloerDomainLimit S)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (i : Fin Dom.k) (q₀ : Dom.tree.Preimage) (hq₀ : q₀ ∈ Dom.tree.puncturedNorm i) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ q : ∀ m : ℕ, (S.rep (Dom.ψ₁ (φ m))).1.2.tree.Preimage,
      (∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (Dom.ψ₁ (φ m))).1.2.tree.main
        (S.rep (Dom.ψ₁ (φ m))).1.2.tree.negEnd (S.rep (Dom.ψ₁ (φ m))).1.2.tree.posEnd
        ((S.rep (Dom.ψ₁ (φ m))).1.2.tree.pieceOf (q m).1) (q m).1) ∧
      Tendsto (fun m => (S.L (Dom.ψ₁ (φ m))).point (q m)) atTop (𝓝 (Dom.L_lim.point q₀)) := by
  obtain ⟨q, hdom, htend⟩ := Dom.exists_approx i q₀ hq₀
  exact ⟨fun m => q (φ m), fun m => hdom (φ m), htend.comp hφ⟩

omit [FiniteDimensional ℝ E] in
theorem FloerDomainLimit.punctured_tendsto_of_subseq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} (Dom : FloerDomainLimit S)
    {ρ : ℕ → ℕ} (hρ : Tendsto ρ atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (i : Fin Dom.k) (q₀ : Dom.tree.Preimage) (hq₀ : q₀ ∈ Dom.tree.puncturedNorm i)
    (q : ∀ m : ℕ, (S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.Preimage)
    (hdom : ∀ m, (q m).2 ∈ AN.cylinderDomain (S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.main
      (S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.negEnd (S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.posEnd
      ((S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1)
    (htend : letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun m => (S.L (Dom.ψ₁ (ρ (φ m)))).point (q m)) atTop (𝓝 (Dom.L_lim.point q₀))) :
    (∀ᶠ m in atTop,
      (S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.pieceOf (q m).1 = Dom.pieceIdx (ρ (φ m)) i) ∧
    Tendsto (fun m => ((S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.cylinder
      ((S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).1)
      atTop (𝓝 (Dom.tree.cylinder i q₀.1 q₀.2).1) ∧
    Tendsto (fun m => ((S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.cylinder
      ((S.rep (Dom.ψ₁ (ρ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
      Dom.sShift (ρ (φ m)) i)
      atTop (𝓝 (Dom.tree.cylinder i q₀.1 q₀.2).2) :=
  Dom.punctured_tendsto i q₀ hq₀ (ρ ∘ φ) (hρ.comp hφ) q hdom htend

omit [FiniteDimensional ℝ E] in
theorem FloerMorseLimit.line_tendsto_of_subseq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S}
    (ML : FloerMorseLimit S Dom) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (i : Fin Dom.k) (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ s ∈ K, ∀ j : Fin n,
      |((S.rep (Dom.ψ₁ (ML.ψ₂ (φ m)))).1.2.line.line (Dom.pieceIdx (ML.ψ₂ (φ m)) i)
          (s + Dom.sShift (ML.ψ₂ (φ m)) i)).val j - (ML.line.line i s).val j| < ε :=
  hφ.eventually (ML.line_tendsto i K hK ε hε)

omit [FiniteDimensional ℝ E] in
theorem FloerInteriorLimit.value_tendsto_of_subseq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}
    (Int : FloerInteriorLimit S Dom ML) {ρ : ℕ → ℕ} (hρ : Tendsto ρ atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (i : Fin Dom.k) (q₀ : Dom.tree.Preimage) (hq₀ : q₀ ∈ Dom.tree.puncturedNorm i)
    (q : ∀ m : ℕ, (S.rep (Dom.ψ₁ (ML.ψ₂ (Int.ψ₃ (ρ (φ m)))))).1.2.tree.Preimage)
    (hdom : ∀ m, (q m).2 ∈ AN.cylinderDomain
      (S.rep (Dom.ψ₁ (ML.ψ₂ (Int.ψ₃ (ρ (φ m)))))).1.2.tree.main
      (S.rep (Dom.ψ₁ (ML.ψ₂ (Int.ψ₃ (ρ (φ m)))))).1.2.tree.negEnd
      (S.rep (Dom.ψ₁ (ML.ψ₂ (Int.ψ₃ (ρ (φ m)))))).1.2.tree.posEnd
      ((S.rep (Dom.ψ₁ (ML.ψ₂ (Int.ψ₃ (ρ (φ m)))))).1.2.tree.pieceOf (q m).1) (q m).1)
    (htend : letI := D.curves.points 0 (2 + S.r)
      Tendsto (fun m => (S.L (Dom.ψ₁ (ML.ψ₂ (Int.ψ₃ (ρ (φ m)))))).point (q m)) atTop
        (𝓝 (Dom.L_lim.point q₀))) :
    Tendsto (fun m => (S.rep (Dom.ψ₁ (ML.ψ₂ (Int.ψ₃ (ρ (φ m)))))).1.2.building.value (q m))
      atTop (𝓝 (Int.map i q₀.1 q₀.2)) :=
  Int.value_tendsto i q₀ hq₀ (ρ ∘ φ) (hρ.comp hφ) q hdom htend

end StageBundles

/-! ### The five flat child obligations (`dependsOn = []`) -/

/-- Child 1 (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN`): genus-0 dual-tree decomposition, uniformization,
continuous cross-ratio cylinder coordinates, limit `FloerCylinderTree` and rigid `L_lim`. -/
noncomputable def TrajCompactLimitDomainStep : Prop :=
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
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x),
        Nonempty (FloerDomainLimit S)

/-- Child 2 (`XT3_HF_TRAJ_COMPACT_LIMIT_GRAPH_TARGET`): pure target geometry constructing the
fixed closed symplectic graph target `(M_big, J_big)` lifting local Floer trajectories to
`J_big`-holomorphic maps. -/
noncomputable def TrajCompactLimitGraphTargetStep : Prop :=
  ContinuationAll →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
    Nonempty (FloerGraphTarget σ)

/-- Child 3 (`XT3_HF_TRAJ_COMPACT_LIMIT_MORSE`): broken Morse flow-line limit extraction and
vertex matching along `Dom : FloerDomainLimit S` using `ContinuationAll` and `S.NoConcentration`. -/
noncomputable def TrajCompactLimitMorseStep : Prop :=
  ContinuationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x),
        S.NoConcentration →
        ∀ (Dom : FloerDomainLimit S),
          Nonempty (FloerMorseLimit S Dom)

/-- Child 4 (`XT3_HF_TRAJ_COMPACT_LIMIT_INTERIOR`): interior and bubble-neck equicontinuity,
smooth solved limit map (with removable singularities across all bubble nodes), finite cylinder
energy, and `HasStableComponent` visibility. -/
noncomputable def TrajCompactLimitInteriorStep : Prop :=
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      FloerEnergyFacts σ γm γp →
      FloerLocalFacts σ →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x),
        S.NoConcentration →
        ∀ (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom),
          FloerGraphTarget σ →
          Nonempty (FloerInteriorLimit S Dom ML)

/-- Child 5 (`XT3_HF_TRAJ_COMPACT_LIMIT_BREAKING`): breaking-neck uncapped orbit asymptotics,
orbit matching across breaking nodes and ends, breaking-neck oscillation control, and
`wholeGraph` Hausdorff convergence yielding `Nonempty (FloerLimitData S)`. -/
noncomputable def TrajCompactLimitBreakingStep : Prop :=
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      FloerEnergyFacts σ γm γp →
      FloerLocalFacts σ →
      ∀ (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x),
        S.NoConcentration →
        ∀ (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom),
          FloerInteriorLimit S Dom ML →
          Nonempty (FloerLimitData S)

end ImplicitAtlas.Full.HF.TrajCompactLimitSplit
end

import ImplicitAtlas.Specs.Full.MC.MorseSingularComparison
import ImplicitAtlas.Specs.Full.MC.MorseSmale
import ImplicitAtlas.Specs.Full.MC.WehrheimStatements
import ImplicitAtlas.Specs.Full.MC.SignedMorseCounts
import ImplicitAtlas.Specs.Full.HF.CappedOrbits

/-!
# MC05 · Pardon §10.5, pp. 106–108, and §C.13.2 · small autonomous Hamiltonians
and the Morse identification of the fixed cylinder

* `onlyCriticalPeriods`, `rotationConstant`: target-locked transparent definitions.
* `cylinderEquation`, `InvariantCylinderStatement`: Lemma 10.5.3 on the main cylinder.
* `SmallHamiltonianIdentification`: p. 105–106 and the hypothesis of Lemma 10.5.4 through the
  real HF01–02 flows (`HF.Flow`), with the Morse / Conley–Zehnder index alignment of §10.5.
* `SalamonZehnderRegularity`: the external input [SZ92, p.1342, Thm. 7.3(1)] of Lemma 10.5.4.
* `SameDimensionOpenStatement`: Lemma 10.5.5.
* `MorseComparison`: the complete to-prove statement of the MC group (§§10.5–10.7).

Every geometric input (Morse–Smale `H₀`, compatible `J`, small `ε`) is a hypothesis of
exactly one conjunct; no construction or compatibility conclusion is assumed.
-/

noncomputable section
open scoped Manifold ContDiff
open Filter Topology
namespace ImplicitAtlas.Full.MC

/-- Target-locked. Pardon p. 106: for every sufficiently small `ε > 0` the time-1 map
of the `ε`-scaled flow fixes exactly `crit`, and every critical point is a constant
orbit (`flow ε t p = p` for all `t`). -/
def onlyCriticalPeriods {M : Type} (crit : Set M) (flow : ℝ → ℝ → M → M) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ p : M,
    (flow ε 1 p = p ↔ p ∈ crit) ∧ (p ∈ crit → ∀ t : ℝ, flow ε t p = p)

/-- Target-locked. The cylinder map `u (t : S¹) (s : ℝ)` is independent of the
`S¹`-coordinate, i.e. it is a fixed point of the rotation action of §10.5. -/
def rotationConstant {M : Type} (u : ℝ → ℝ → M) : Prop := ∀ t s : ℝ, u t s = u 0 s

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-- The cylinder map `u : ℝ_t → ℝ_s → X` as a map on the product `ℝ × ℝ`. -/
def cylinderMap (u : ℝ → ℝ → X) : ℝ × ℝ → X := fun p => u p.1 p.2

/-- The Floer equation for the autonomous Hamiltonian `f` on the cylinder `ℝ_t × ℝ_s`
in the invariant form of §10.2: the `t`-derivative vanishes and
`J · ∂_s u + X_f(u) = 0`. By `invariantGraph_iff` the second equation says
`∂_s u = gradient J f (u)`. -/
def cylinderEquation (J : CompatibleJ M) (f : X → ℝ) (u : ℝ → ℝ → X) : Prop :=
  ∀ t s : ℝ,
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (cylinderMap u) (t, s) ∧
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (cylinderMap u) (t, s) ((1, 0) : ℝ × ℝ) = 0 ∧
    J.val.ac.endo (u t s)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (cylinderMap u) (t, s) ((0, 1) : ℝ × ℝ)) +
      AN.hamiltonianField M.symp f (u t s) = 0

/-- Lemma 10.5.3 on the main cylinder: an `S¹`-invariant cylinder map solves the Floer
equation iff its `t`-slice is a gradient line of `f` (ascending time, as in `gradientLine`).
Pardon (p. 106): "Since `(C,𝓁,u)` is `S¹`-invariant, the function `u : C◦ᵢ → M` must be
independent of the `S¹`-coordinate, and hence (examining the ∂̄-equation) is simply a Morse
flow line of `H`"; "every stable Morse trajectory gives rise to a stable Floer trajectory
which is `S¹`-invariant". -/
def InvariantCylinderStatement (J : CompatibleJ M) (f : X → ℝ) : Prop :=
  ∀ u : ℝ → ℝ → X, rotationConstant u →
    (cylinderEquation J f u ↔ gradientLine J f (fun s => u 0 s))

/-- Pardon pp. 105–106 and the hypothesis of Lemma 10.5.4, through the real flows of
HF01–02. For a Morse–Smale pair `(J, H₀)` and sufficiently small `ε > 0`:
the `ε`-scaled Hamiltonian `ε·H₀` has a flow (`HF.Flow`) whose time-1 fixed points are
exactly the critical points of `H₀`, every critical point is a constant orbit
(`onlyCriticalPeriods`), every fixed point is nondegenerate (`HF.Regular`), and the capped
constant orbit at a critical point `p` carries the Conley–Zehnder index `morseIndex E H₀ p`
(the grading of `P = crit(H) × π` in §10.5 is the Morse index plus the cap grading). -/
def SmallHamiltonianIdentification (M : GW.ClosedSymplectic E X) (J : CompatibleJ M)
    (H₀ : X → ℝ) : Prop :=
  ∀ F : GradientFlow J H₀, IsMorseSmale F →
    ∃ δ : ℝ, 0 < δ ∧
      (∃ flow : ℝ → ℝ → X → X,
        (∀ ε : ℝ, 0 < ε → ∃ (H : HF.Hamiltonian M) (Φ : HF.Flow H),
          (∀ (x : X) (t : AN.FloerTime), H.value x t = ε * H₀ x) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, flow ε t = Φ.evolution t) ∧
        onlyCriticalPeriods (criticalLocus E H₀) flow) ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) δ, ∀ (H : HF.Hamiltonian M),
        (∀ (x : X) (t : AN.FloerTime), H.value x t = ε * H₀ x) →
        ∀ (D : HF.DiskChain) (Φ : HF.Flow H), HF.Regular Φ ∧
          ∀ p ∈ criticalLocus E H₀, ∃ π : HF.P_H D H p,
            π.val.base.loop = (fun _ : HF.LoopCircle => p) ∧
              HF.conleyZehnder D Φ π ((morseIndex E H₀ p : ℤ))

/-- External input of Lemma 10.5.4, Salamon–Zehnder [SZ92, p.1342, Thm. 7.3(1)]: for the
zero simplex and `H = ε·H₀` with `ε > 0` sufficiently small, every `S¹`-invariant Floer
trajectory (a gradient line of `H₀` from `p` to `q` by Lemma 10.5.3) is regular, i.e. the
linearized Floer operator at `u` is surjective. `Reg` is the regularity predicate of the
cylinder moduli space built in HF03; HF06 instantiates it with the surjectivity of the
linearized operator and obtains `M(σ₀,p,q)^{S¹} ⊆ M(σ₀,p,q)^reg`. -/
def SalamonZehnderRegularity (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (H₀ : X → ℝ)
    (Reg : (ℝ → ℝ → X) → Prop) : Prop :=
  ∀ F : GradientFlow J H₀, IsMorseSmale F →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) δ, ∀ (H : HF.Hamiltonian M),
        (∀ (x : X) (t : AN.FloerTime), H.value x t = ε * H₀ x) →
        ∀ u : ℝ → ℝ → X, rotationConstant u → cylinderEquation J H₀ u →
          (∃ p q : X, p ∈ criticalLocus E H₀ ∧ q ∈ criticalLocus E H₀ ∧
            Tendsto (fun s => u 0 s) atBot (𝓝 p) ∧ Tendsto (fun s => u 0 s) atTop (𝓝 q)) →
          Reg u

/-- Lemma 10.5.5. Let `Y` be a topological manifold with corners (`A`) and `K ⊆ Y` a
closed subset. If the restriction of the corner stratification induces on `K` a
manifold-with-corners structure (`B`) of the same dimension `m` — the corner depth of
every point of `K` computed in `A` equals the depth computed in `B` — then `K` is open. -/
def SameDimensionOpenStatement (Y : Type) [TopologicalSpace Y] (m : ℕ)
    (A : TopologicalManifoldWithCorners Y m) (K : Set Y)
    (B : TopologicalManifoldWithCorners ↥K m) : Prop :=
  IsClosed K →
    (∀ y : ↥K, ∀ c ∈ A.charts, (y : Y) ∈ c.e.source → ∀ d ∈ B.charts, y ∈ d.e.source →
      c.depth (y : Y) = d.depth y) →
    IsOpen (K : Set Y)

/-- The complete to-prove statement of the MC group (Pardon §§10.5–10.7 and C.13.2), over
the concrete objects of MC01–04: Morse–Smale gradient flows (`MorseSmaleStatement`), the
Wehrheim cornered model of broken Morse lines (`BrokenPairStatement`, Prop. 10.5.2), the
Morse / singular comparison input (`Comparison.StandardMorse`, Thm. 10.7.1 and (10.7.5)),
the fixed-cylinder identification (Lemma 10.5.3), the small autonomous Hamiltonian
identification with index alignment (pp. 105–106, Lemma 10.5.4), and the same-dimension
openness Lemma 10.5.5. The Salamon–Zehnder input is stated separately in
`SalamonZehnderRegularity` because its regularity predicate belongs to HF03. -/
def MorseComparison : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
    [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    MorseSmaleStatement M ∧ Comparison.StandardMorse M ∧
    (∀ (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f), IsMorseSmale F →
      ∀ (n : ℕ) (Λ : Type) (p q : X × Λ), BrokenPairStatement J f n Λ p q) ∧
    (∀ (J : CompatibleJ M) (f : X → ℝ), InvariantCylinderStatement J f) ∧
    (∀ (J : CompatibleJ M) (H₀ : X → ℝ), SmallHamiltonianIdentification M J H₀) ∧
    ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ) (A : TopologicalManifoldWithCorners Y m)
      (K : Set Y) (B : TopologicalManifoldWithCorners ↥K m), SameDimensionOpenStatement Y m A K B

end ImplicitAtlas.Full.MC
end

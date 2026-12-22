import ImplicitAtlas.Specs.Full.EL.FredholmLine
import ImplicitAtlas.Specs.Full.AN.Floer.SmoothBuilding
import ImplicitAtlas.Specs.Full.AN.PointwiseEquations

/-! Pardon, §C.13.2 (pp. 192–193), §C.1.6 and Proposition C.11.1.
An ordered pair (p,q) has positive orbit p and negative orbit q.  In particular
the Hamiltonian H₀ at negative infinity is paired with q.  Use turns for time.
The input contains no capping disc and no equation for the interpolating map. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Filter ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Full.EL

/-- Package the closed symplectic target of §10. -/
structure FloerTarget : Type 1 where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  B : Type
  [topB : TopologicalSpace B]
  I : ModelWithCorners ℝ E B
  boundaryless : Set.range I = Set.univ
  M : Type
  [top : TopologicalSpace M]
  [hausdorff : T2Space M]
  [compact : CompactSpace M]
  [charts : ChartedSpace B M]
  σ : SymplecticStructure I M

attribute [instance] FloerTarget.group FloerTarget.space FloerTarget.topB FloerTarget.top
  FloerTarget.hausdorff FloerTarget.compact FloerTarget.charts

variable {T : FloerTarget}

/-- The nondegeneracy test is at this orbit alone.  A local flow on a
neighbourhood of the segment suffices. -/
def NondegenerateFloerLoop (T : FloerTarget) (H : T.M → FloerTime → ℝ)
    (γ : FloerTime → T.M) : Prop :=
  ∃ (U : Set T.M) (φ : ℝ → T.M → T.M), IsOpen U ∧ γ 0 ∈ U ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod T.I) T.I ∞ (Function.uncurry φ)
      (Set.Icc 0 1 ×ˢ U) ∧
    (∀ x ∈ U, φ 0 x = x ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsFloerSolutionAt T.σ H (fun r => φ r x) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, φ t (γ 0) = γ (t : FloerTime)) ∧
    ∃ h : φ 1 (γ 0) = γ 0, ∀ v : TangentSpace T.I (γ 0),
      (h ▸ mfderiv T.I T.I (φ 1) (γ 0) v : TangentSpace T.I (γ 0)) = v → v = 0

structure FloerEnd (T : FloerTarget) where
  H : T.M → FloerTime → ℝ
  smoothH : ContMDiff (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, ℝ) ∞
    (fun z : ℝ × T.M => H z.2 (z.1 : FloerTime))
  loop : FloerTime → T.M
  smooth : ContMDiff 𝓘(ℝ, ℝ) T.I ∞ (fun t : ℝ => loop (t : FloerTime))
  ode : ∀ t, IsFloerSolutionAt T.σ H (fun s : ℝ => loop (s : FloerTime)) t
  nondegenerate : NondegenerateFloerLoop T H loop

/-- Forget the cap without restricting the general endpoint type to contractible loops. -/
def FloerEnd.ofCapped {H : T.M → FloerTime → ℝ} (γ : FloerCappedOrbit T.σ H)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × T.M => H z.2 (z.1 : FloerTime)))
    (hn : NondegenerateFloerLoop T H γ.loop) : FloerEnd T :=
  ⟨H, hs, γ.loop, γ.smooth, γ.ode, hn⟩

/-- No asymptotic operator or spectral theorem is part of an endpoint. -/
abbrev FloerEnd.Frame (p : FloerEnd T) (J : AlmostComplexStructure T.I T.M) (n : ℕ) :=
  OrbitFrame T.σ J (fun t x => p.H x (t : FloerTime))
    (fun t : ℝ => p.loop (t : FloerTime)) (EuclideanSpace ℝ (Fin n))

/-- Directly exclude the closed interval [-δ,δ] in the weak graph of C.11.2.
This includes the rank-zero case without asking for a least eigenvalue. -/
def FloerEnd.avoids (p : FloerEnd T) (J : AlmostComplexStructure T.I T.M) (δ : ℝ) : Prop :=
  ∀ n (G : p.Frame J n) (u : ↥(orbitH1 (EuclideanSpace ℝ (Fin n)))) (a : ℝ),
    u.val ≠ 0 → G.graph u.val (a • u.val) → δ < |a|

theorem FloerEnd.avoids_iff (p : FloerEnd T) (J : AlmostComplexStructure T.I T.M)
    (δ : ℝ) (n : ℕ) (G : p.Frame J n) (A : OrbitOperator (EuclideanSpace ℝ (Fin n)))
    (h : G.isAsymptoticOperator A) :
    (∀ (u : ↥(orbitH1 (EuclideanSpace ℝ (Fin n)))) (a : ℝ),
      u.val ≠ 0 → G.graph u.val (a • u.val) → δ < |a|) ↔
      (∀ a ∈ endEigenvalues _ A, δ < |a|) := by
  constructor
  · rintro he a ⟨u, hu, ha⟩
    exact he u a hu ((h.2 u _).mpr ha)
  · intro he u a hu ha
    exact he a ⟨u, hu, (h.2 u _).mp ha⟩

/-- The raw coefficient paths.  Endpoint J's may vary between data sets. -/
structure FloerCylinderPath (T : FloerTarget) (p q : FloerEnd T) where
  H : ℝ → T.M → FloerTime → ℝ
  smoothH : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) 𝓘(ℝ, ℝ) ∞
    (fun z : (ℝ × ℝ) × T.M => H z.1.2 z.2 (z.1.1 : FloerTime))
  J : ℝ → AlmostComplexStructure T.I T.M
  smoothJ : letI := T.σ.manifold
            ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
              (fun z : ℝ × TangentBundle T.I T.M =>
                (⟨z.2.1, (J z.1).endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M))
  compatible : ∀ s, T.σ.IsCompatibleWith (J s)
  minus : AlmostComplexStructure T.I T.M
  plus : AlmostComplexStructure T.I T.M
  atMinus : ∀ᶠ s in atBot, H s = q.H ∧ J s = minus
  atPlus : ∀ᶠ s in atTop, H s = p.H ∧ J s = plus

variable {p q r : FloerEnd T}

/-- C.1.6: common small weights for both signs of the spectrum. -/
def FloerCylinderPath.admissible (P : FloerCylinderPath T p q) (k : ℕ) (δ : ℝ) : Prop :=
  6 ≤ k ∧ 0 < δ ∧ δ < 1 ∧ q.avoids P.minus δ ∧ p.avoids P.plus δ

theorem FloerCylinderPath.shrink (P : FloerCylinderPath T p q) {k : ℕ} {δ ε : ℝ}
    (h : P.admissible k δ) (hp : 0 < ε) (hle : ε ≤ δ) : P.admissible k ε :=
  ⟨h.1, hp, hle.trans_lt h.2.2.1, fun n G u a hn ha => hle.trans_lt (h.2.2.2.1 n G u a hn ha),
    fun n G u a hn ha => hle.trans_lt (h.2.2.2.2 n G u a hn ha)⟩

/-- In o_{p,q} ⊗ o_{q,r} the left member is at larger s. -/
def FloerCylinderPath.matches (P : FloerCylinderPath T p q)
    (Q : FloerCylinderPath T q r) : Prop := P.minus = Q.plus

/-- Frame and gap existence are statements, not extra input. -/
def FloerEndAnalysis : Prop :=
  ∀ (T : FloerTarget) (p : FloerEnd T) (J : AlmostComplexStructure T.I T.M),
    T.σ.IsCompatibleWith J →
    (∃ n, Nonempty (p.Frame J n)) ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ p.avoids J δ

/-- Continuous cylinder, compactified in the s direction.  The coordinate
s = ρ/(1-ρ²) agrees with AN.compactifiedCylinderMap.  Both endpoint
identifications are part of the map, not choices of caps. -/
structure FloerCylinderMap (T : FloerTarget) (p q : FloerEnd T) where
  u : C(FloerTime × ℝ, T.M)
  negative : TendstoLoopUniformly (fun z => u (unitCircleToAngle.symm z.1, z.2))
    (fun t => q.loop (unitCircleToAngle.symm t)) atBot
  positive : TendstoLoopUniformly (fun z => u (unitCircleToAngle.symm z.1, z.2))
    (fun t => p.loop (unitCircleToAngle.symm t)) atTop

def FloerCylinderMap.compactify (U : FloerCylinderMap T p q) (z : FloerTime × ℝ) : T.M :=
  if z.2 ≤ -1 then q.loop z.1
  else if 1 ≤ z.2 then p.loop z.1
  else U.u (z.1, z.2 / (1 - z.2 ^ 2))

@[simp] theorem FloerCylinderMap.negative_value (U : FloerCylinderMap T p q) (t : FloerTime) :
    U.compactify (t, -1) = q.loop t := by simp [compactify]

@[simp] theorem FloerCylinderMap.positive_value (U : FloerCylinderMap T p q) (t : FloerTime) :
    U.compactify (t, 1) = p.loop t := by norm_num [compactify]

/-- Fields shared by (C.13.4) before imposing Sobolev membership. -/
structure FloerCylinderInput : Type 1 where
  target : FloerTarget
  p : FloerEnd target
  q : FloerEnd target
  path : FloerCylinderPath target p q
  map : FloerCylinderMap target p q
  k : ℕ
  δ : ℝ
  small : path.admissible k δ

end ImplicitAtlas.Full.EL
end

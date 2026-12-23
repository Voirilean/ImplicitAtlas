import Mathlib
import ImplicitAtlas.Specs.Full.HF.FloerThickening
import ImplicitAtlas.Specs.Full.AN.GluingOrientation
import ImplicitAtlas.Specs.Full.FA.FlowAtlas
import ImplicitAtlas.Specs.Full.FA.FlowDescent

/-!
# Pardon Prop. 10.3.3, Lemma 10.3.4, Thm. 10.3.5, Def. 10.4.1 · regular atlas and the Hamiltonian Floer object (card HF05)

Pardon, arXiv:1309.2370v6, §10.3 pp. 103–106 and §10.4 pp. 106–107, with Appendix C.1.6, (C.2.1), C.13
and (7.2.4)–(7.2.5) of §7.2.

* **The virtual dimension** (`flowDimension`): `vdim M(σ, p, q)^{≤𝔰} := gr(q) − gr(p) + dim σ − 1 − codim 𝔰`
  (p. 104, end of Definition 10.3.2; the integer of Def. 7.2.1 (iii) / (7.2.4), the `μ` of the
  stratum dimensions of the flow category diagram of Theorem 10.3.5).
* **The local model (10.3.2) of a projection** (`ProjectionCoord`, `ProjectionChart`,
  `ProjectionChart.IsOpenChart`): a chart of a map `s : X → W` at `x` in which `s` is the projection
  `V × target → target` on open sets.
* **The residual and the linearization** (`ThickenedData.residual`, `ThickenedLinearization`,
  `LinearizationBundle`, `LinearizationScheme`): the residual of the `I`-thickened equation (10.3.1)
  of HF04 (its terms go through the antilinear projection `AN.antilinearPart`); the linearization with
  the curve `C` fixed and `u, ℓ, e` varying jointly, as a based section with the projection of the
  perturbation coefficients and the derivative `D₀` at the base point (C.1.6, (C.2.1), (C.5.9)).
* **The regular locus** (`ThickenedTrajectory.IsRegular`, `RegularPackage`, `regularSet`): trivial
  automorphism group and `v ↦ (D₀ v, pr v)` onto.
* **Prop. 10.3.3** (`RegularOpen`, `RegularLocalModel`, `RegularOriented`): openness and nonnegative
  virtual dimension; the local model of a submersion onto the obstruction space `E_I = ∏_{α∈I} E_α`;
  the coherent trivialization of the orientation local system, invariant under `Γ_I`.
* **Def. 3.1.1 and Prop. 10.3.3(ii)** (`StabilizationStatement`): complement projection on the larger
  thickening near the zero fibre over the smaller regular locus. **Lemma 10.3.4**
  (`DomainStabilization`): stabilization of the domain.
* **The sign laws (7.2.4)–(7.2.5)** (`productOrientationLaw`, `faceOrientationLaw`).
* **Theorem 10.3.5** (`FloerAtlasStatement`) and **Definition 10.4.1** (`FloerObjectStatement`).

Nothing is proved here and nothing is assumed: every `Prop` below is an obligation.  The identification
of the Fredholm lines with the Fredholm orientations of the linearized operators
(`AN.FloerOrientationIdentification`), the transports of C.13.2 and the dictionary between the
equivariant corner atlas and the thickened moduli spaces are left to the implementation cards.
-/

noncomputable section
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Full.HF

/-! ### The virtual dimension `vdim M(σ, p, q)^{≤𝔰}` -/

/-- **The virtual dimension of `M(σ, p, q)^{≤𝔰}_I`** (Pardon p. 104, end of Definition 10.3.2):
`vdim M(σ,p,q)^{≤𝔰} := gr(q) − gr(p) + dim σ − 1 − codim 𝔰`, with `gp = gr(p)`, `gq = gr(q)`,
`n = dim σ` and `c = codim 𝔰`.  This is the integer `μ` of Def. 7.2.1 (iii) / (7.2.4). -/
def flowDimension (gp gq : ℤ) (n c : ℕ) : ℤ := gq - gp + (n : ℤ) - 1 - (c : ℤ)

/-! ### The local model (10.3.2) of a projection -/

/-- The coordinates of a `ProjectionChart`: a point of the fibre `V` and a point of the base `W`
(the latter lies in the chart's `target`, see `ProjectionChart.IsOpenChart`). -/
structure ProjectionCoord (V W : Type) : Type where
  val : V × W

/-- **The local model (10.3.2) of a projection**, the submersion property of an implicit atlas
(Def. 3.2.1) as used in Prop. 10.3.3 (ii): a chart of a map `s : X → W` at `x : X` consisting of open
sets `source ⊆ X`, `target ⊆ W`, a point of `source` over `x`, and coordinates with values in
`V × target` whose second component is `s` (so `s` is the projection `V × target → target` on
`source`). -/
structure ProjectionChart {X V W : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace W]
    (s : X → W) (x : X) where
  source : Set X
  target : Set W
  srcOpen : IsOpen source
  tgtOpen : IsOpen target
  atPoint : x ∈ source
  coord : ↥source → ProjectionCoord V W
  projects : ∀ y : ↥source, (coord y).val.2 = s y.val

/-- A projection chart is a *chart* (the local model of a submersion): the coordinates take values in
`V × target` and give a homeomorphism of `source` onto an open subset of `V × W`. -/
def ProjectionChart.IsOpenChart {X V W : Type} [TopologicalSpace X] [TopologicalSpace V]
    [TopologicalSpace W] {s : X → W} {x : X} (a : ProjectionChart (V := V) s x) : Prop :=
  (∀ y : ↥a.source, (a.coord y).val.2 ∈ a.target) ∧
    ∃ r : Set (V × W), IsOpen r ∧ ∃ e : ↥a.source ≃ₜ ↥r,
      ∀ y : ↥a.source, (e y : V × W) = (a.coord y).val

/-! ### The ambient data of HF04 (Definition 10.3.1–10.3.2) -/

section Thickened
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

variable {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}

/-- **The residual of the `I`-thickened `∂̄`-equation (10.3.1)**:
`∂̄u + ∑_{α ∈ I} λ_α(e_α)(φ_α, u)`, the `α`-th term `ThickenedData.term` (projected onto the
antilinear part by `AN.antilinearPart`) extended by zero off `C_α`; a function on the tangent vectors
of the normalization of `C`.  The equation holds iff the residual vanishes
(`ThickenedData.equation_iff_residual`, proved in `Impl/Full/HF/FloerAtlas/Residual.lean`). -/
def ThickenedData.residual (d : ThickenedData J k) : d.traj.tree.Preimage × ℂ → E × (ℝ × ℝ) :=
  fun x => d.traj.dbar x + ∑ α ∈ Finset.univ, extendedTerm (d.termDomain α) (d.term α) x

/-- **The linearization of the `I`-thickened equation (10.3.1)** at the `I`-thickened trajectory `a`
(Pardon p. 105, with C.1.6, (C.2.1) and (C.5.9)): a joint variation `v ∈ W` of the map `u`, the time
labels `ℓ` and the coefficients `e`, with the curve `C` (the nodal tree) fixed; `Y` is the space of
`J^σ(ℓ(s))`-antilinear `1`-forms with values in `TM`, read pointwise through `eval`; `basedSection` is
the based section `F : v ↦ ∂̄u_{ξ(v)} + ∑_α λ_α(e_α + δe_α(v))(φ_α, u_{ξ(v)})` of (10.3.1), whose
zero locus is the `I`-thickened equation of the perturbed trajectory; `projection` is the projection
`pr` of the perturbation coefficients onto `E_I/E'_I`; `linearized` is the derivative `D₀` of the based
section at the base point (the regularity of C.1.6 / (C.5.9) is that `v ↦ (D₀ v, pr v)` is onto, see
`ThickenedTrajectory.IsRegular`; the bridge to the gluing charts of AN08 `GluingGermStatement` /
`ProductProjectedChart` is left to the implementation). -/
structure ThickenedLinearization (W Y Zq : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Zq] [NormedSpace ℝ Zq]
    (a : ThickenedTrajectory J k) where
  /-- The based section `F` of (10.3.1) at the base point `(ξ, δℓ, δe) = 0`. -/
  basedSection : W → Y
  /-- Pointwise evaluation of the target on the tangent vectors of the normalization of `C`. -/
  eval : Y → (a.traj.tree.Preimage × ℂ) → E × (ℝ × ℝ)
  eval_linear : ∀ (c : ℝ) (y y' : Y), eval (c • y + y') = fun x => c • eval y x + eval y' x
  /-- Section values are determined by pointwise evaluation; hidden target
  directions cannot create fictitious residual or surjectivity. -/
  eval_injective : Function.Injective eval
  /-- The projection `pr` of the perturbation coefficients `E_I → E_I/E'_I`. -/
  projection : W →L[ℝ] Zq
  /-- The linearized operator `D₀` of the `I`-thickened equation (10.3.1) at the base point: the
  derivative at `0` of the based section, with the curve `C` fixed and `u, ℓ, e` varying jointly. -/
  linearized : W →L[ℝ] Y
  linearized_deriv : HasFDerivAt basedSection linearized 0

  /-- Off-shell perturbation: the data of the smooth building, varying line,
  marked points and coefficients, WITHOUT the equation (10.3.1). -/
  vary : W → ThickenedData J k
  vary_zero : vary 0 = a.toThickenedData
  /-- The curve C is fixed; its equality transports the normalization
  and tangent-vector arguments. -/
  curveFixed : ∀ v, (vary v).traj.tree = a.traj.tree
  /-- The base point solves (10.3.1). -/
  section_zero : basedSection 0 = 0
  /-- Pointwise equality with the actual off-shell residual, not merely
  equality of zero loci. The fixed-tree equality identifies the domains
  of evaluation; the target is the model tangent space used by residual. -/
  residual_eval : ∀ (v : W) (x : a.traj.tree.Preimage × ℂ),
    eval (basedSection v) x =
      (vary v).residual
        (cast (congrArg (fun T : AN.FloerCylinderTree k => T.Preimage × ℂ)
          (curveFixed v).symm) x)

namespace ThickenedLinearization
variable {W Y Zq : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Zq] [NormedSpace ℝ Zq]
  {a : ThickenedTrajectory J k} (L : ThickenedLinearization W Y Zq a)

/-- Evaluation sends the zero section to zero, by linearity. -/
theorem eval_zero (x : a.traj.tree.Preimage × ℂ) : L.eval 0 x = 0 := by
  have h := congrFun (L.eval_linear 1 0 0) x
  have h' : L.eval 0 x + 0 = L.eval 0 x + L.eval 0 x := by simpa using h
  exact (add_left_cancel h').symm

/-- The zero-locus equation is now a theorem of the pointwise faithful
residual comparison, rather than an axiom about already-solved variations. -/
theorem vary_equation (v : W) :
    (∀ x : a.traj.tree.Preimage × ℂ, L.eval (L.basedSection v) x = 0) ↔
      (L.vary v).Equation := by
  change (∀ x : a.traj.tree.Preimage × ℂ, L.eval (L.basedSection v) x = 0) ↔
    (∀ y : (L.vary v).traj.tree.Preimage × ℂ, (L.vary v).residual y = 0)
  let e : ((L.vary v).traj.tree.Preimage × ℂ) = (a.traj.tree.Preimage × ℂ) :=
    congrArg (fun T : AN.FloerCylinderTree k => T.Preimage × ℂ) (L.curveFixed v)
  constructor
  · intro h y
    have hy := h (cast e y)
    rw [L.residual_eval] at hy
    change (L.vary v).residual (cast e.symm (cast e y)) = 0 at hy
    simpa using hy
  · intro h x
    rw [L.residual_eval]
    exact h _

/-- The actual Banach-space section vanishes exactly on solutions. -/
theorem basedSection_zero_iff (v : W) :
    L.basedSection v = 0 ↔ (L.vary v).Equation := by
  constructor
  · intro h
    apply (L.vary_equation v).mp
    intro x
    rw [h, L.eval_zero]
  · intro h
    apply L.eval_injective
    funext x
    exact ((L.vary_equation v).mpr h x).trans (L.eval_zero x).symm

/-- Nonzero actual residual gives a nonzero based-section value. In the
old interface the same variation was already required to solve the equation,
making every residual evaluation zero. -/
theorem basedSection_ne_zero_of_residual (v : W)
    (y : (L.vary v).traj.tree.Preimage × ℂ)
    (hn : (L.vary v).residual y ≠ 0) : L.basedSection v ≠ 0 := by
  intro h
  have he := (L.basedSection_zero_iff v).mp h
  exact hn (show (L.vary v).residual y = 0 from he y)

end ThickenedLinearization

/-- Linearization data together with their Banach spaces (the spaces of C.1 depend on the curve). -/
structure LinearizationBundle (a : ThickenedTrajectory J k) where
  carrier : Type
  target : Type
  quotient : Type
  [instCarrier : NormedAddCommGroup carrier]
  [modCarrier : NormedSpace ℝ carrier]
  [instTarget : NormedAddCommGroup target]
  [modTarget : NormedSpace ℝ target]
  [instQuotient : NormedAddCommGroup quotient]
  [modQuotient : NormedSpace ℝ quotient]
  data : ThickenedLinearization carrier target quotient a

/-- A **linearization scheme**: linearization data at every `I`-thickened trajectory. -/
abbrev LinearizationScheme (J : Finset (FloerThickeningIndex U σ γm γp)) : Type 1 :=
  (a : AnyThickened J) → LinearizationBundle a.2

/-- **The regular `I`-thickened trajectories** (Pardon p. 105): the automorphism group is trivial
(`Subsingleton (Iso a a)`; stability only requires it to be finite) and the linearized operator `D₀`
of the `I`-thickened equation (10.3.1), with the curve fixed and `u, ℓ, e` varying jointly, is onto —
the regularity of C.1.6 / (C.5.9): `v ↦ (D₀ v, pr v)` is onto (`W → Y × (E_I/E'_I)`). -/
def ThickenedTrajectory.IsRegular (a : ThickenedTrajectory J k) (b : LinearizationBundle a) : Prop := by
  letI := b.instCarrier
  letI := b.modCarrier
  letI := b.instTarget
  letI := b.modTarget
  letI := b.instQuotient
  letI := b.modQuotient
  exact Subsingleton (ThickenedTrajectory.Iso a a) ∧
    Function.Surjective (fun v : b.carrier => (b.data.linearized v, b.data.projection v))

/-! ### The atlas data on `M̄(σ, p, q)^{≤𝔰}_I` -/

/-- The data of an implicit atlas chart structure on `M̄(σ, p, q)^{≤𝔰}_I` (Prop. 10.3.3): the metric
data (the Gromov topology of HF04), a linearization scheme (hence the regular locus), the
finite-dimensional obstruction space `E_I = ∏_{α ∈ I} E_α` with its coordinates, the section
`s_I : M̄_I → E_I`, the Fredholm orientation lines of the linearizations (C.13.2) and their transport
along relabeling isomorphisms. -/
structure RegularPackage (J : Finset (FloerThickeningIndex U σ γm γp)) (Z : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] where
  md : ThickenedMetricData J
  linearization : LinearizationScheme J
  /-- The `α`-th coordinate of the obstruction space `E_I = ∏_{α ∈ I} E_α`. -/
  coordinate : ∀ α : J, Z → α.1.datum.obstruction.carrier
  /-- The section `s_I = (e_α)_{α ∈ I}`. -/
  obstructionSection : ThickenedModuli J → Z
  sectionCoeff : ∀ (a : StableThickened J) (α : J), coordinate α (obstructionSection (Quot.mk _ a)) = a.1.2.coeff α
  /-- The Fredholm orientation lines of the linearizations (C.13.2). -/
  fred : (a : AnyThickened J) → Type
  [fredGroup : ∀ a, AddCommGroup (fred a)]
  /-- The transport of the Fredholm orientation along a relabeling isomorphism (C.13.2). -/
  transport : ∀ (g : ∀ α : J, α.1.datum.Γ) {k : ℕ} (a b : ThickenedTrajectory J k),
    Nonempty (ThickenedTrajectory.Twisted g a b) → fred ⟨k, a⟩ ≃ₗ[ℤ] fred ⟨k, b⟩

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The virtual dimension of the regular locus seen as a topological manifold:
`vdim M(σ,p,q)^{≤𝔰}_I + dim E_I`. -/
def RegularPackage.dimension (pkg : RegularPackage J Z) (gp gq : ℤ) (c : ℕ) : ℤ :=
  flowDimension gp gq n c + (Module.finrank ℝ Z : ℤ)

/-- **The regular locus** `M(σ,p,q)^{≤𝔰}_I ⊆ M̄(σ,p,q)^{≤𝔰}_I`: the classes of stable `I`-thickened
trajectories that are regular (well-definedness is an obligation of the implementation). -/
def regularSet (pkg : RegularPackage J Z) : Set (ThickenedModuli J) :=
  {x | ∃ a : StableThickened J, Quot.mk _ a = x ∧ (a.1.2).IsRegular (pkg.linearization a.1)}

/-! ### Proposition 10.3.3 -/

/-- **Prop. 10.3.3 (i)**: the regular locus is open in `M̄(σ,p,q)^{≤𝔰}_I`, and its shifted dimension
`vdim M(σ,p,q)^{≤𝔰} + dim E_I` is nonnegative at every regular point. -/
def RegularOpen (pkg : RegularPackage J Z) (gp gq : ℤ) (c : ℕ) : Prop := by
  letI := thickenedModuliTopology pkg.md
  exact IsOpen (regularSet pkg) ∧ ∀ x ∈ regularSet pkg, 0 ≤ pkg.dimension gp gq c


/-- For the integer dimension d of the first factor, k corner coordinates
are nonnegative and the other d-k are real. The local coordinates lie in
an open subset of this model, not necessarily the entire vector space. -/
abbrev FloerCornerFactor (d k : ℕ) :=
  (Fin k → NNReal) × EuclideanSpace ℝ (Fin (d - k))

/-- Each chart directly recovers the complementary obstruction section
as projection to the W-coordinate. Its source is open in X, not merely
in the vanishing set, and its image is open in the corner product model. -/
def FloerCornerProjectionAt {X : Type*} {W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    (s : X → W) (S : Set X) (x : X) (d : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ d ∧
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧
      ∃ O : Set (FloerCornerFactor d k × W), IsOpen O ∧
        ∃ e : ↥V ≃ₜ ↥O, ∀ y : ↥V, (e y).val.2 = s y.val

/-- Prop. 10.3.3(ii), case I=J: the regular thickening has local dimension
vdim + dim E_I, exactly once, allowing orthant charts. The complementary
obstruction space is zero in this case; the full section s_I is NOT claimed
to be a submersion throughout the I-regular locus. The integer is required
to be nonnegative before using toNat. -/
def RegularLocalModel (pkg : RegularPackage J Z) (gp gq : ℤ) (c : ℕ) : Prop := by
  letI := thickenedModuliTopology pkg.md
  let d := pkg.dimension gp gq c
  exact (∃ e : Z ≃ₗ[ℝ] (∀ α : J, α.1.datum.obstruction.carrier),
    ∀ z α, e z α = pkg.coordinate α z) ∧
    ∀ x ∈ regularSet pkg, 0 ≤ d ∧
    ∃ k : ℕ, k ≤ d.toNat ∧
      ∃ V : Set (ThickenedModuli J), IsOpen V ∧ x ∈ V ∧ V ⊆ regularSet pkg ∧
        ∃ O : Set (FloerCornerFactor d.toNat k), IsOpen O ∧ Nonempty (↥V ≃ₜ ↥O)

/-- **Prop. 10.3.3 (iii)** (coherent trivialization of the orientation local system): every regular
point carries the Fredholm orientation line of its linearization (free of rank one over `ℤ`); the local
system is trivial — one line `L` trivializes it over the whole regular locus — and the trivialization
is coherent: it is invariant under the group `Γ_I = ∏ S_{r_α}`, the relabeling isomorphisms
transporting the Fredholm lines (C.13.2). -/
def RegularOriented (pkg : RegularPackage J Z) (L : Type) [AddCommGroup L] : Prop := by
  letI := pkg.fredGroup
  exact
    (∀ a : StableThickened J, (a.1.2).IsRegular (pkg.linearization a.1) →
      Nonempty (pkg.fred a.1 ≃ₗ[ℤ] ℤ)) ∧
    ∃ t : ∀ a : StableThickened J, (a.1.2).IsRegular (pkg.linearization a.1) → L ≃ₗ[ℤ] pkg.fred a.1,
      ∀ (g : ∀ α : J, α.1.datum.Γ) {k : ℕ} (a b : ThickenedTrajectory J k)
        (h : Nonempty (ThickenedTrajectory.Twisted g a b))
        (ha : a.IsRegular (pkg.linearization ⟨k, a⟩)) (hsa : a.IsStable)
        (hb : b.IsRegular (pkg.linearization ⟨k, b⟩)) (hsb : b.IsStable),
        (t ⟨⟨k, b⟩, hsb⟩ hb).toLinearMap =
          (pkg.transport g a b h).toLinearMap ∘ₗ (t ⟨⟨k, a⟩, hsa⟩ ha).toLinearMap

/-! ### Lemma 10.3.4 · stabilization from `I` to `J ⊇ I` -/

variable {J' : Finset (FloerThickeningIndex U σ γm γp)} {Z' : Type} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']


/-- The actual new coordinate projection in (10.3.2). The old and new
obstruction factors are linearly identified with the products of their
specified component spaces. The two projections must recover the actual
coordinate maps of both regular packages, not just abstract dimensions. -/
structure ComplementObstructionCoordinates (pkg : RegularPackage J Z)
    (pkg' : RegularPackage J' Z') (h : J ⊆ J') (ρ : Z' →L[ℝ] Z)
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] where
  split : Z' ≃ₗ[ℝ] (Z × W)
  old : Z ≃ₗ[ℝ] (∀ α : J, α.1.datum.obstruction.carrier)
  new : W ≃ₗ[ℝ] (∀ α : {α : J' // α.1 ∉ J}, α.1.1.datum.obstruction.carrier)
  oldProj : ∀ z, (split z).1 = ρ z
  oldCoord : ∀ z α, old z α = pkg.coordinate α z
  restrictCoord : ∀ z (α : J), old (split z).1 α =
    pkg'.coordinate ⟨α.1, h α.2⟩ z
  newCoord : ∀ z (α : {α : J' // α.1 ∉ J}), new (split z).2 α =
    pkg'.coordinate α.1 z


/-- The direct-sum identification fixes the obstruction ranks, hence the
larger thickening dimension equals the smaller dimension plus precisely
the number of new obstruction directions. -/
theorem ComplementObstructionCoordinates.finrank_split
    {pkg : RegularPackage J Z} {pkg' : RegularPackage J' Z'} {h : J ⊆ J'}
    {ρ : Z' →L[ℝ] Z} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (C : ComplementObstructionCoordinates pkg pkg' h ρ W) :
    Module.finrank ℝ Z' = Module.finrank ℝ Z + Module.finrank ℝ W := by
  simpa [Module.finrank_prod] using C.split.finrank_eq

/-- The new component is zero if and only if every actual added
obstruction coordinate vanishes. -/
theorem ComplementObstructionCoordinates.new_zero_iff
    {pkg : RegularPackage J Z} {pkg' : RegularPackage J' Z'} {h : J ⊆ J'}
    {ρ : Z' →L[ℝ] Z} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (C : ComplementObstructionCoordinates pkg pkg' h ρ W)
    (z : Z') : (C.split z).2 = 0 ↔
      ∀ α : {α : J' // α.1 ∉ J}, pkg'.coordinate α.1 z = 0 := by
  constructor
  · intro hz α
    rw [← C.newCoord, hz, map_zero]
    rfl
  · intro hz
    apply C.new.injective
    rw [map_zero]
    funext α
    exact (C.newCoord z α).trans (hz α)

/-- Proposition 10.3.3(ii), compatibility/open-image and transversality
axioms of Definition 3.1.1, also (10.6.1). The domain of the forgetful map
is the zero fibre, whereas its image is open in the SMALLER thickening.
Regularity pulls back in the forward direction only. The complementary
section, not the old section composed with forgetting, has a projection
chart in the ambient larger thickening at every point over the smaller
regular locus. Its fibre dimension is vdim + dim E_I; the target is
the complement E_(J-I). This corrects the former misleading attribution
of these claims to the domain-stabilization lemma 10.3.4. -/
def StabilizationStatement (pkg : RegularPackage J Z) (pkg' : RegularPackage J' Z') (h : J ⊆ J')
    (ψ : ↥(thickenedFootprint h) → ThickenedModuli J) (ρ : Z' →L[ℝ] Z) (gp gq : ℤ) (c : ℕ) : Prop := by
  letI := thickenedModuliTopology pkg'.md
  letI := thickenedModuliTopology pkg.md
  exact ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : FiniteDimensional ℝ W)
      (C : ComplementObstructionCoordinates pkg pkg' h ρ W),
    let sNew := fun x : ThickenedModuli J' => (C.split (pkg'.obstructionSection x)).2
    IsOpen (Set.range ψ) ∧
    Continuous ψ ∧
    (∀ x : ThickenedModuli J', x ∈ thickenedFootprint h ↔ sNew x = 0) ∧
    (∀ (b : StableThickened J') (a : ThickenedTrajectory J b.1.1)
        (hx : Quot.mk _ b ∈ thickenedFootprint h),
      a.IsStable → ThickenedData.IsRestriction h b.1.2.toThickenedData a.toThickenedData →
      ∃ a' : StableThickened J, ψ ⟨Quot.mk _ b, hx⟩ = Quot.mk _ a' ∧
        a'.1.1 = b.1.1 ∧ HEq a'.1.2 a) ∧
    (∀ x : ↥(thickenedFootprint h), pkg.obstructionSection (ψ x) = ρ (pkg'.obstructionSection x.val)) ∧
    (∀ x : ↥(thickenedFootprint h), ψ x ∈ regularSet pkg →
      x.val ∈ regularSet pkg' ∧ 0 ≤ pkg.dimension gp gq c ∧
      pkg'.dimension gp gq c = pkg.dimension gp gq c + (Module.finrank ℝ W : ℤ) ∧
      FloerCornerProjectionAt sNew (regularSet pkg') x.val (pkg.dimension gp gq c).toNat)

/-- **Lemma 10.3.4**, stabilization of the domain: every stable `I`-thickened trajectory is the
restriction of a stable `J`-thickened trajectory (`J ⊇ I`, the new coefficients vanish) whose
automorphism group is trivial. -/
def DomainStabilization (J₀ : Finset (FloerThickeningIndex U σ γm γp)) : Prop :=
  ∀ a : StableThickened J₀, ∃ (J' : Finset (FloerThickeningIndex U σ γm γp)) (h : J₀ ⊆ J'),
    ∃ b : ThickenedTrajectory J' a.1.1, b.IsStable ∧ Subsingleton (ThickenedTrajectory.Iso b b) ∧
      (∀ α : J', α.1 ∉ J₀ → b.coeff α = 0) ∧
      ThickenedData.IsRestriction h b.toThickenedData a.1.2.toThickenedData

/-! ### The orientation sign laws (7.2.4)–(7.2.5) -/

/-- **(7.2.4)** for the product maps of the Hamiltonian Floer flow category (gluing two regular
trajectories along a common orbit): the orientation of the glued trajectory is the product of the
orientations of the factors, up to the sign `flowSign k g = (−1)^{k + g}` (`g = gr(p)`, `k` the index
of the glued orbit), through the gluing identification `τ` of C.13.2 (Hofer gluing of the Fredholm
orientations, `AN.FloerHoferGluing`). -/
def productOrientationLaw (k : ℕ) (g : ℤ) (Apq Aqr Apr : Type) [AddCommGroup Apq] [AddCommGroup Aqr]
    [AddCommGroup Apr] (glued : Apq → Aqr → Apr) (τ : TensorProduct ℤ Apq Aqr ≃ₗ[ℤ] Apr) : Prop :=
  ∀ a : Apq, ∀ b : Aqr, FA.productOrientation k g (glued a b) (τ (TensorProduct.tmul ℤ a b))

/-- **(7.2.5)** for the face maps (breaking a regular trajectory at a cylinder): the orientation of
the boundary is the orientation of the trajectory tensored with the sign `(−1)^{k + gr(p)}`
(`FA.faceOrientation`: `−x = sign • y`), through the deletion identification `δ` of C.13.2. -/
def faceOrientationLaw (k : ℕ) (g : ℤ) (A A' : Type) [AddCommGroup A] [AddCommGroup A']
    (del : A → A') (δ : A ≃ₗ[ℤ] A') : Prop :=
  ∀ a : A, FA.faceOrientation k g (del a) (δ a)

/-! ### Theorem 10.3.5 and Definition 10.4.1 -/

section Atlas
variable {Zb : FA.SemiBase.{0}} {Pgen : FA.Generators.{0, 0} Zb} {H : Type} [Group H]

/-- **Theorem 10.3.5**: `A^{HF}` is a π-equivariant implicit atlas on the flow category `M/J_•^H(M)`
(Definition 10.2.3): the equivariant flow category diagram `E` of the capped Hamiltonian orbits over
the continuation cells, with `H = π` (the cap-change group `capChangeGroup`), carries a π-equivariant
corner atlas `A` (Definition 7.2.4) and a π-equivariant coherent orientation `ω` (Def. 7.2.6, the
(7.2.4)–(7.2.5) laws), whose strata over `(σ, p, q)` have the virtual dimensions `flowDimension`
(Def. 7.2.1 (iii)), and the corner data over `(σ, p, q)` are the `I`-thickened moduli spaces of HF04
with their regular loci: Prop. 10.3.3 (i)–(iii) for the top stratum and Lemma 10.3.4 for all
index sets. -/
def FloerAtlasStatement (pkg : RegularPackage J Z) (gp gq : ℤ)
    (E : FA.EquivariantFlowCategoryDiagram Zb Pgen H) : Prop :=
  ∃ A : FA.EquivariantCornerAtlas E, ∃ orient : FA.CornerAtlas.EquivariantCoherentOrientation E A,
    RegularOpen pkg gp gq 0 ∧ RegularLocalModel pkg gp gq 0 ∧
    ∃ (L : Type) (_ : AddCommGroup L), RegularOriented pkg L ∧
    ∀ J₀ : Finset (FloerThickeningIndex U σ γm γp), DomainStabilization J₀

/-- **Definition 10.4.1** (the Hamiltonian Floer object): the implicit atlas of Theorem 10.3.5 on
`M/J_•^H(M)` determines, through §7 (FA 7.7.6, `FA.FloerTheory`), the object
`F_H : J_•^H(M) → H⁰(Ch_R)` over the coefficient ring `R` (`ℚ[[π]]`), a single object on a
contractible parameter; the datum needed from the flow category is the graded `H`-action `Γ` on the
generators compatible with `E`.  The Morse–Floer model of §8.7.4 (HF06 → FC02) gives a second object;
no canonical isomorphism between the two models is postulated. -/
def FloerObjectStatement (R : Type) [CommRing R] (pkg : RegularPackage J Z) (gp gq : ℤ)
    (E : FA.EquivariantFlowCategoryDiagram Zb Pgen H) : Prop :=
  FloerAtlasStatement pkg gp gq E → FA.FloerTheory →
    ∃ A : FA.EquivariantCornerAtlas E, ∃ orient : FA.CornerAtlas.EquivariantCoherentOrientation E A,
      ∃ Γ : FA.GradedActionGroup H, Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a

end Atlas

end Thickened


/-! Numerical and topological regression examples for the HF05 correction.
These are concrete proofs, not claims of Floer gluing. -/

/-- Virtual dimension -1 is permitted when E_I has rank 2: the regular
dimension is 1 and is not 1+2=3. -/
example : flowDimension 0 0 0 0 = -1 ∧
    flowDimension 0 0 0 0 + 2 = 1 ∧
    flowDimension 0 0 0 0 + 2 + 2 ≠ 1 := by
  norm_num [flowDimension]

/-- The old AN parameter order would imply a linear equivalence R² ≃ R
when the true target has rank 1. This is impossible, independent of the
geometric source and map. -/
example : ¬ AN.TopologicalSubmersionAt (M := ℝ × ℝ) (Z := ℝ)
    Prod.snd Set.univ (0,0) 2 1 := by
  rintro ⟨U, hU, hx, hS, e, φ, hp⟩
  have h := φ.finrank_eq
  simp at h

/-- Even a regular projection with a one-dimensional new obstruction has
a non-open zero fibre in the ambient thickening. -/
example : ¬ IsOpen {x : ℝ × ℝ | x.2 = 0} := by
  intro h
  have hp := h.preimage (continuous_const.prod_mk continuous_id :
    Continuous (fun y : ℝ => ((0 : ℝ), y)))
  have he : (fun y : ℝ => ((0 : ℝ), y)) ⁻¹' {x : ℝ × ℝ | x.2 = 0} =
      ({0} : Set ℝ) := by ext y; rfl
  rw [he] at hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hp 0 (by simp)
  have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hz : r / 2 = 0 := hball hmem
  linarith

/-! ### The acceptance checks of the card, restated -/

example (gp gq : ℤ) (n c : ℕ) :
    flowDimension gp gq n c = gq - gp + (n : ℤ) - 1 - (c : ℤ) := rfl

example {X V W : Type} [TopologicalSpace X] [TopologicalSpace V]
    [TopologicalSpace W] {s : X → W} {x : X} (a : ProjectionChart (V := V) s x) :
    IsOpen a.source ∧ IsOpen a.target ∧ x ∈ a.source ∧
      ∀ y : ↥a.source, (a.coord y).val.2 = s y.val :=
  ⟨a.srcOpen, a.tgtOpen, a.atPoint, a.projects⟩

end ImplicitAtlas.Full.HF
end

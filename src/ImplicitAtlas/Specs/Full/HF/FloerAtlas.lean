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
* **Lemma 10.3.4** (`StabilizationStatement`, `DomainStabilization`): stabilization from `I` to `J ⊇ I`.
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
  /-- The projection `pr` of the perturbation coefficients `E_I → E_I/E'_I`. -/
  projection : W →L[ℝ] Zq
  /-- The linearized operator `D₀` of the `I`-thickened equation (10.3.1) at the base point: the
  derivative at `0` of the based section, with the curve `C` fixed and `u, ℓ, e` varying jointly. -/
  linearized : W →L[ℝ] Y
  linearized_deriv : HasFDerivAt basedSection linearized 0
  /-- The perturbed `I`-thickened trajectory `(C, ℓ + δℓ, u_ξ, φ, e + δe)` for the variation `v`. -/
  vary : W → ThickenedTrajectory J k
  vary_zero : vary 0 = a
  /-- The curve `C` is fixed. -/
  curveFixed : ∀ v, (vary v).traj.tree = a.traj.tree
  /-- The base point solves (10.3.1). -/
  section_zero : basedSection 0 = 0
  /-- The based section vanishes iff the perturbed trajectory solves (10.3.1). -/
  vary_equation : ∀ v : W, (∀ x : a.traj.tree.Preimage × ℂ, eval (basedSection v) x = 0) ↔
    (vary v).toThickenedData.Equation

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

/-- **Prop. 10.3.3 (i)**: the regular locus is open in `M̄(σ,p,q)^{≤𝔰}_I`, and its virtual dimension
`vdim M(σ,p,q)^{≤𝔰}_I` is nonnegative at every regular point. -/
def RegularOpen (pkg : RegularPackage J Z) (gp gq : ℤ) (c : ℕ) : Prop := by
  letI := thickenedModuliTopology pkg.md
  exact IsOpen (regularSet pkg) ∧ ∀ x ∈ regularSet pkg, 0 ≤ pkg.dimension gp gq c

/-- **Prop. 10.3.3 (ii)** (the local model, (10.3.2)): every regular point has an open neighbourhood
`U` inside the regular locus, homeomorphic to a space `Y` that is locally Euclidean of dimension
`vdim M_I + dim E_I`, on which the section `s_I` is a submersion onto `E_I` of fibre dimension
`vdim M_I`: `M(σ,p,q)_I` is a topological manifold of the virtual dimension and `s_I` is locally a
projection (a `ProjectionChart`). -/
def RegularLocalModel (pkg : RegularPackage J Z) (gp gq : ℤ) (c : ℕ) : Prop := by
  letI := thickenedModuliTopology pkg.md
  let d := (pkg.dimension gp gq c).toNat
  let m := Module.finrank ℝ Z
  refine (∀ x ∈ regularSet pkg, 0 ≤ pkg.dimension gp gq c ∧ ?_)
  exact ∃ U : Set (ThickenedModuli J), ∃ hU : IsOpen U, ∃ hxU : x ∈ U, U ⊆ regularSet pkg ∧
    ∃ Y : Type, ∃ _ : TopologicalSpace Y, ∃ e : ↥U ≃ₜ Y,
      AN.LocallyEuclideanOfDimension (Set.univ : Set Y) (d + m) ∧
      AN.TopologicalSubmersionAt (M := Y) (Z := Z) (fun y => pkg.obstructionSection (e.symm y).val) Set.univ
        (e ⟨x, hxU⟩) d m ∧
      ∃ V : Type, ∃ _ : TopologicalSpace V, AN.LocallyEuclideanOfDimension (Set.univ : Set V) d ∧
        ∃ a : ProjectionChart (V := V) (s := fun y : Y => pkg.obstructionSection (e.symm y).val) (e ⟨x, hxU⟩),
          a.IsOpenChart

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

/-- **Lemma 10.3.4** (a): for `I ⊆ J`, on the footprint `U_{IJ}` (HF04 `thickenedFootprint`) the
footprint is open in `M̄_J`, the `J`-regular locus over `U_{IJ}` is the inverse image under the
forgetful map `ψ_{IJ}` of the `I`-regular locus, the sections satisfy (10.3.2)
`s_I ∘ ψ_{IJ} = ρ ∘ s_J` for the projection `ρ : E_J → E_I`, and `ψ_{IJ}` is a submersion on the
regular part of the footprint (locally the projection `V × E_{J∖I} → V` of the local models). -/
def StabilizationStatement (pkg : RegularPackage J Z) (pkg' : RegularPackage J' Z') (h : J ⊆ J')
    (ψ : ↥(thickenedFootprint h) → ThickenedModuli J) (ρ : Z' →L[ℝ] Z) (gp gq : ℤ) (c : ℕ) : Prop := by
  letI := thickenedModuliTopology pkg'.md
  let d := (pkg'.dimension gp gq c - (Module.finrank ℝ Z : ℤ)).toNat
  exact
    IsOpen (thickenedFootprint h) ∧
    (∀ x : ↥(thickenedFootprint h), x.val ∈ regularSet pkg' ↔ ψ x ∈ regularSet pkg) ∧
    (∀ x : ↥(thickenedFootprint h), pkg.obstructionSection (ψ x) = ρ (pkg'.obstructionSection x.val)) ∧
    (∀ x : ↥(thickenedFootprint h), x.val ∈ regularSet pkg' →
      ∃ U : Set ↥(thickenedFootprint h), ∃ hU : IsOpen U, ∃ hxU : x ∈ U,
        (∀ y ∈ U, y.val ∈ regularSet pkg') ∧
        ∃ Y : Type, ∃ _ : TopologicalSpace Y, ∃ e : ↥U ≃ₜ Y,
          AN.TopologicalSubmersionAt (M := Y) (Z := Z)
            (fun y => pkg.obstructionSection (ψ (e.symm y).val)) Set.univ (e ⟨x, hxU⟩) d
            (Module.finrank ℝ Z))

/-- **Lemma 10.3.4** (b), stabilization of the domain: every stable `I`-thickened trajectory is the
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

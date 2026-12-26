import ImplicitAtlas.Specs.Full.WT.StableInput
import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import ImplicitAtlas.Specs.Full.EL.StabilizationCharts

/-!
# WT02 · Pardon Def. 5.1.1, 5.4.2, 9.3.1: represented classes and actual pushforward equations

Pardon, *Implicit atlases and virtual fundamental cycles* (arXiv:1309.2370v6),
Remark 2.2.1, Def. 5.1.1 (p. 41), Def. 5.4.2 (pp. 45–46), Prop. 9.2.6 (pp. 97–98),
footnote 33 (p. 96), and Def. 9.3.1 (pp. 98–100).

* `indexSet P J : Type`: small rigidified representatives of Gromov–Witten thickening data
  using fixed-size parameter/total/obstruction spaces (Remark 2.2.1, fn. 33), preserving
  actual equivariant data and covering.
* `destination P`, `stEval P J`: the target space `M̄_{g,n} × Xⁿ` and the continuous
  tautological stabilization-evaluation map from `maps P J`.
* `atlasRealization P J A O e`: chart-by-chart equivariant identification of `A` with the
  GW07 implicit atlas `GW.gwAtlas` (spaces, actions, coordinates, footprints, regular loci,
  footprint transitions) together with Prop. 9.2.6's canonical complex orientation identification.
* `singularImage P c`: the natural singular-to-Steenrod comparison on `destination P`,
  characterized by the partition-nerve stage equations `SA.Shadow.Matches` of (5.0.1).
* `pullTest P J A O e f η`: rational Čech pullback along the passed-in continuous map `f`,
  composed with the finite-CW derived-duality pairing on `destination P` and the canonical
  complex orientation trivialization of `O` (never an arbitrary linear comparison map).
* `realizesLift P J A O e v z`: checks via SA05's `[s_*]` derived duality (Def. 5.4.2) that
  `z` is the absolute Steenrod homology lift of the same virtual fundamental class functional `v`.
* `pushEquations`, `represented`, `RepresentedPushStatement`: the two pushforward equations,
  the representation criterion, and the pending existence, uniqueness, and compatibility statements.
-/

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped Classical Manifold ContDiff

namespace ImplicitAtlas.Full.WT

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Degree-first Steenrod pushforward alias for `WT` -/
namespace SA

/-- The covariant pushforward on Steenrod homology in degree `d` induced by `f : C(X, Y)`
(Pardon Def. A.9.11, (A.9.9)), matching the degree-first convention of `NeighborhoodShadow`. -/
abbrev steenrodPush (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (d : ℤ) (f : C(X, Y)) :
    ImplicitAtlas.Full.SA.SteenrodH R X d ⟶ ImplicitAtlas.Full.SA.SteenrodH R Y d :=
  ImplicitAtlas.Full.SA.steenrodPushH R f d

end SA

/-! ### Destination space and tautological stabilization-evaluation map -/

/-- The target space `M̄_{g,n} × Xⁿ` of the Gromov–Witten evaluation map (Def. 9.3.1),
in `TopCat.{0}`.  When `DMspace P.g P.n` is nonempty (always true in the stable range
`2g + n > 2`, proved in `DMSpaceStatement`), this is literally `DMspace P.g P.n × (Fin n → X)`. -/
def destination (P : Input) : TopCat.{0} :=
  if Nonempty (DMspace P.g P.n) then
    TopCat.of (↥(DMspace P.g P.n) × (Fin P.n → P.X.space))
  else
    TopCat.of PUnit

theorem destination_eq (P : Input) (h : Nonempty (DMspace P.g P.n)) :
    destination P = TopCat.of (↥(DMspace P.g P.n) × (Fin P.n → P.X.space)) := by
  unfold destination
  rw [if_pos h]

/-- Existence of a Gromov-topology presentation carrying the continuous tautological map
(the exact condition governing `WT.maps`). -/
def HasTautologicalGromov (P : Input) (J : Tame P.X) : Prop :=
  ∃ (D : GW.GraphMetrics P.X.space)
    (h : DM.BasisLaws (GW.gromovBasis (J := J.toTameJ) (β := P.homologyClass)
      (g := P.g) (n := P.n) D)),
    GW.GromovTests D J.toTameJ P.homologyClass P.g P.n ∧ TautologicalStatement P J D h

/-- The continuous tautological stabilization-evaluation map
`stEval P J : M̄^β_{g,n}(X) → M̄_{g,n} × Xⁿ` (Def. 9.3.1).
When `HasTautologicalGromov P J` holds (and `DMspace P.g P.n` is nonempty), this is the
actual continuous map `GW.tautologicalMap coarse` transported along `equivShrink`. -/
def stEval (P : Input) (J : Tame P.X) : C(maps P J, destination P) :=
  if hdm : Nonempty (DMspace P.g P.n) then
    let eDest : TopCat.of (↥(DMspace P.g P.n) × (Fin P.n → P.X.space)) ⟶ destination P :=
      (eqToIso (destination_eq P hdm).symm).hom
    if hex : HasTautologicalGromov P J then
      let coarse : GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n → DMspace P.g P.n :=
        hex.choose_spec.choose_spec.2.choose
      have hcont_gromov : @Continuous _ _
          (GW.gromovTopology hex.choose J.toTameJ P.homologyClass P.g P.n hex.choose_spec.choose)
          _ (GW.tautologicalMap coarse) :=
        hex.choose_spec.choose_spec.2.choose_spec.2
      have hcont_maps : Continuous (fun x : maps P J =>
          GW.tautologicalMap coarse
            ((equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)).symm x)) := by
        have htop : (maps P J).str =
            TopologicalSpace.coinduced
              (equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n))
              (GW.gromovTopology hex.choose J.toTameJ P.homologyClass P.g P.n
                hex.choose_spec.choose) := by
          unfold maps
          exact dif_pos hex
        rw [continuous_iff_le_induced]
        change (maps P J).str ≤ _
        rw [htop]
        rintro s ⟨u, hu, rfl⟩
        change (GW.gromovTopology hex.choose J.toTameJ P.homologyClass P.g P.n
          hex.choose_spec.choose).IsOpen
          ((equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)) ⁻¹'
            ((fun x => GW.tautologicalMap coarse
              ((equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)).symm x)) ⁻¹' u))
        have hpre :
            (equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)) ⁻¹'
              ((fun x => GW.tautologicalMap coarse
                ((equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)).symm x)) ⁻¹' u) =
              GW.tautologicalMap coarse ⁻¹' u := by
          ext x
          simp
        rw [hpre]
        letI : TopologicalSpace (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n) :=
          GW.gromovTopology hex.choose J.toTameJ P.homologyClass P.g P.n hex.choose_spec.choose
        exact hcont_gromov.isOpen_preimage u hu
      ⟨fun x => eDest (GW.tautologicalMap coarse
          ((equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)).symm x)),
        eDest.continuous.comp hcont_maps⟩
    else if hne : Nonempty (maps P J) then
      let a : GW.StableMap J.toTameJ P.homologyClass P.g P.n :=
        Quotient.out ((equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)).symm
          hne.some)
      ContinuousMap.const _ (eDest (hdm.some, fun i => a.u (a.domain.mark i)))
    else
      ⟨fun x => (hne ⟨x⟩).elim,
        continuous_iff_isClosed.mpr fun s _ => by
          have hpre : (fun x : maps P J => ((hne ⟨x⟩).elim : destination P)) ⁻¹' s = ∅ :=
            Set.eq_empty_iff_forall_not_mem.mpr fun x _ => hne ⟨x⟩
          rw [hpre]
          exact isClosed_empty⟩
  else
    let eUnit : TopCat.of PUnit ⟶ destination P :=
      (eqToIso (by unfold destination; rw [if_neg hdm])).hom
    ContinuousMap.const _ (eUnit PUnit.unit)

/-! ### Small rigidified index set for thickening data (Remark 2.2.1, fn. 33) -/

/-- Fixed-size parameter/total/obstruction data encoding a Gromov–Witten thickening datum
with rigidification in `Type 0` (Pardon Remark 2.2.1 & footnote 33, pp. 96, 100). -/
structure SmallThickeningData (P : Input) (J : Tame P.X) : Type where
  /-- Number of auxiliary markings `r`. -/
  r : ℕ
  range_ok : GW.markedRange P.g P.n r
  /-- Fixed-size finite covering group `Γ = Fin cardΓ`. -/
  cardΓ : ℕ
  grpΓ : Group (Fin cardΓ)
  /-- Fixed-size real obstruction representation `E = ℝ^{dimE}` with `Γ`-action. -/
  dimE : ℕ
  repE : @MonoidHom (Fin cardΓ)
    (EuclideanSpace ℝ (Fin dimE) →L[ℝ] EuclideanSpace ℝ (Fin dimE))
    grpΓ.toMulOneClass _
  /-- Incidence divisor carrier and boundary subsets in `P.X.space`. -/
  divisorCarrier : Set P.X.space
  divisorBdry : Set P.X.space
  /-- Fixed-size parameter-space model `M ⊆ ℕ × BaseModel` and total space `C ⊆ ℕ × TotalModel`. -/
  baseSubset : Set (ℕ × DM.BaseModel P.g (P.n + r))
  totalSubset : Set (ℕ × DM.TotalModel P.g (P.n + r))
  /-- Rigidified curve codes over the parameter space. -/
  rigidCode : ↥baseSubset → CurveCode P.g (P.n + r)
  /-- Rigidification tag distinguishing copies in a covering family. -/
  tag : ℕ

/-- A small rigidified datum `α` matches an actual GW04 thickening datum `β` when it
preserves the auxiliary mark count, incidence divisor subsets, equivariant obstruction
representation, and fixed-size rigidified parameter/total curve spaces. -/
def MatchesThickeningDatum (P : Input) (J : Tame P.X) {atlas : GW.ThickeningAtlas}
    (α : SmallThickeningData P J) (β : GW.ThickeningDatum P.g P.n atlas J.toTameJ) : Prop :=
  letI : Group (Fin α.cardΓ) := α.grpΓ
  ∃ (hr : β.r = α.r),
    β.D.carrier = α.divisorCarrier ∧
    β.D.bdry = α.divisorBdry ∧
    ∃ (eΓ : β.family.Γ ≃* Fin α.cardΓ)
      (eE : β.obstruction.E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin α.dimE))
      (eM : β.family.M ≃ ↥α.baseSubset)
      (_eC : β.family.C ≃ ↥α.totalSubset),
      (∀ γ v, eE (β.obstruction.act γ v) = α.repE (eΓ γ) (eE v)) ∧
      (∀ m, Nonempty (GW.MarkedCurve.Iso (hr ▸ (β.family.obj m).val) (α.rigidCode (eM m)).curve))

/-- **Remark 2.2.1 & footnote 33**: the small (`Type`) index set of all rigidified
Gromov–Witten thickening data for `(P, J)`. -/
def indexSet (P : Input) (J : Tame P.X) : Type :=
  {α : SmallThickeningData P J //
    ∃ (atlas : GW.ThickeningAtlas) (β : GW.ThickeningDatum P.g P.n atlas J.toTameJ),
      MatchesThickeningDatum P J α β}

/-- An implicit atlas on `maps P J` of virtual dimension `degree P` indexed by `indexSet P J`. -/
abbrev ChartAtlas (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)] :=
  GA.Atlas (maps P J) (indexSet P J) (degree P)

/-- The compact Čech cohomology `Ȟ^{degree P}(M̄^β_{g,n}(X); o_{rel ∂})` of an implicit atlas. -/
abbrev SourceCech (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ) :=
  HA.compactCechH (VA.orientationComplex O A.boundary) (degree P)

/-! ### Chart-by-chart GW07 atlas realization and Prop. 9.2.6 complex orientation -/

/-- Vertices of the standard centered affine `n`-simplex spanned by an ordered basis `b`:
`v 0 = -∑ i, b i` and `v (i + 1) = b i`, which contains `0` in its interior and is positively
oriented with respect to `b` (`det(v_{i+1} - v_0) = n + 1 > 0`). -/
def basisSimplexVertices {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Basis (Fin n) ℝ E) : Fin (n + 1) → E :=
  Fin.cons (- ∑ i : Fin n, b i) (fun i => b i)

/-- The continuous affine `n`-simplex in `E` with vertices `basisSimplexVertices b`. -/
def basisSimplex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Basis (Fin n) ℝ E) : C(HA.stdSimplex n, E) where
  toFun u := ∑ k : Fin (n + 1), ((u.val k : NNReal) : ℝ) • basisSimplexVertices b k
  continuous_toFun :=
    continuous_finset_sum _ fun k _ =>
      (NNReal.continuous_coe.comp ((continuous_apply k).comp continuous_subtype_val)).smul
        continuous_const

/-- `c ∈ H_n(E, E ∖ {0}; ℚ)` is the canonical local homology class determined by the ordered
basis `b` of `E` (Pardon Def. 4.1.1): the homology class of the relative singular cycle
`basisSimplex b` (which generates `H_n(E, E ∖ {0}; ℚ)` by `HA.affineSimplex_generates`). -/
def IsBasisLocalClass {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Basis (Fin n) ℝ E)
    (c : (HA.singularPair ℚ ({0}ᶜ : Set E)).homology n) : Prop :=
  let σ : C(HA.stdSimplex n, E) := basisSimplex b
  ∃ z : (HA.singularPair ℚ ({0}ᶜ : Set E)).cycles n,
    (HA.singularPair ℚ ({0}ᶜ : Set E)).iCycles n z =
      ((HA.singularPairProj ℚ ({0}ᶜ : Set E)).f n).hom'
        (Finsupp.single (σ : C(HA.stdSimplex n, TopCat.of E)) (1 : ℚ)) ∧
    (HA.singularPair ℚ ({0}ᶜ : Set E)).homologyπ n z = c

/-- A real ordered frame `f : Fin (dim K) → K` is complex-oriented with respect to a complex
structure `J_K : K →ₗ[ℝ] K` when `dim K = 2r` and `f (2k + 1) = J_K (f (2k))` for all `k`. -/
def IsComplexFrame {K : Type} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    (J_K : K →ₗ[ℝ] K) (f : EL.DetFrame.Frame K) : Prop :=
  ∃ (r : ℕ) (hr : Module.finrank ℝ K = 2 * r),
    ∀ k : Fin r,
      f ⟨2 * k.val + 1, by omega⟩ = J_K (f ⟨2 * k.val, by omega⟩)

/-- Canonical `ℚ`-germ of `θ(1)` at `x ∈ maps P J` in the stalk `O.fiber x`. -/
def orientationUnitGerm {X : Type} [TopologicalSpace X] (O : GA.OrientationSystem X ℚ)
    (θ : (HA.constantOpen (X := X) (ModuleCat.of ℚ ℚ)).diagram ≅ O.openModule.diagram)
    (x : X) : ↥(O.fiber x) :=
  (HA.openGerm O.openModule ⊤ x (Set.mem_univ x)).hom
    ((θ.hom.app (op ⊤)).hom
      (((HA.toConstantOpen (X := X) (ModuleCat.of ℚ ℚ)).app (op ⊤)).hom (1 : ℚ)))

/-- Equivariant chart-by-chart matching data `(eΓ, eE, φ)` identifying `A : ChartAtlas P J`
with the GW07 implicit atlas `GW.gwAtlas`. -/
def MatchesGWData (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (atlas : GW.ThickeningAtlas) (S : Set (indexSet P J))
    (data : ↥S → GW.ThickeningDatum P.g P.n atlas J.toTameJ)
    (τ : ∀ I : Finset ↥S, TopologicalSpace (GW.GWSpace data P.homologyClass I))
    (hs : ∀ I : Finset ↥S, Small.{0} (GW.GWSpace data P.homologyClass I))
    (h : GW.ChartLaws data P.homologyClass hs τ)
    (hst : GW.ForgetStableStatement data P.homologyClass)
    (hb : GW.ForgetBijection hst)
    (hf : GW.FootLaws data P.homologyClass hs h hst hb)
    (hA : GW.AtlasLaws data P.homologyClass hs h
      (GW.gwFootprints data P.homologyClass hs h hst hb hf) (degree P))
    (hcompact : @CompactSpace _ (GW.chartTop data P.homologyClass hs τ ∅))
    (hcov : GW.Covering data P.homologyClass hst)
    (eΓ : ∀ α : ↥S, A.lab.Γ α.val ≃* (GW.gwLabels data).Γ α)
    (eE : ∀ α : ↥S, A.lab.E α.val ≃ₗ[ℝ] (GW.gwLabels data).E α)
    (φ : ∀ I : Finset ↥S,
      letI := GW.chartTop data P.homologyClass hs τ ∅
      haveI := hcompact
      haveI := h.t2 ∅
      let GWA := GW.gwAtlas data P.homologyClass hs h hst hb hf (degree P) hA hcov hcompact
      A.charts.space (I.map ⟨Subtype.val, Subtype.val_injective⟩) ≃ₜ GWA.charts.space I) : Prop :=
  letI := GW.chartTop data P.homologyClass hs τ ∅
  haveI := hcompact
  haveI := h.t2 ∅
  let GWA := GW.gwAtlas data P.homologyClass hs h hst hb hf (degree P) hA hcov hcompact
  let emb : ↥S ↪ indexSet P J := ⟨Subtype.val, Subtype.val_injective⟩
  (∀ (α : ↥S) (γ : A.lab.Γ α.val) (v : A.lab.E α.val),
    eE α (A.lab.ρ α.val γ v) = GWA.lab.ρ α (eΓ α γ) (eE α v)) ∧
  (∀ x : maps P J,
    GW.chartToStableMap data hs (GWA.base.symm (φ ∅ (A.base x))) =
      (equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)).symm x) ∧
  (∀ (I : Finset ↥S) (γ : GA.Gamma A.lab (I.map emb)) (y : A.charts.space (I.map emb)),
    φ I (A.charts.act (I.map emb) γ y) =
      GWA.charts.act I
        (fun a : ↥I => eΓ a.val (γ ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩))
        (φ I y)) ∧
  (∀ (I : Finset ↥S) (a : ↥I) (y : A.charts.space (I.map emb)),
    eE a.val (A.charts.coord (I.map emb)
        ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩ y) =
      GWA.charts.coord I a (φ I y)) ∧
  (∀ (I K : Finset ↥S), I ⊆ K →
    φ I '' A.charts.foot (I.map emb) (K.map emb) = GWA.charts.foot I K) ∧
  (∀ (I : Finset ↥S), φ I '' A.charts.reg (I.map emb) = GWA.charts.reg I) ∧
  (∀ (I K : Finset ↥S) (hIK : I ⊆ K)
    (y : ↥(GA.extraZero A.charts (I.map emb) (K.map emb)))
    (y' : ↥(GA.extraZero GWA.charts I K)),
    φ K y.val = y'.val →
      φ I (A.transitions.psi (I.map emb) (K.map emb) (Finset.map_subset_map.mpr hIK) y).val =
        (GWA.transitions.psi I K hIK y').val)

private def castLabE {ι : Type} (L : GA.Labels.{0, 0} ι) {a b : ι} (h : a = b) :
    L.E a ≃ₗ[ℝ] L.E b := by
  subst h
  exact LinearEquiv.refl ℝ _

/-- Linear equivalence transporting `M.E` of a vertical regularity model `M` to the obstruction
space `GA.E A.lab (I.map emb)` via `M.coeff`, `ObstructionModule.coords`, and `eE`. -/
def modelObsEquiv {P : Input} {J : Tame P.X}
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    {A : ChartAtlas P J} {atlas : GW.ThickeningAtlas} {S : Set (indexSet P J)}
    {data : ↥S → GW.ThickeningDatum P.g P.n atlas J.toTameJ}
    (eE : ∀ α : ↥S, A.lab.E α.val ≃ₗ[ℝ] (GW.gwLabels data).E α)
    (I : Finset ↥S) {a : GW.ThickenedMap J.toTameJ P.homologyClass (GW.FinFam data I)}
    {k : ℕ} {p : ℝ} (M : GW.Vertical.Model a k p) :
    M.E ≃ₗ[ℝ] GA.E A.lab (I.map ⟨Subtype.val, Subtype.val_injective⟩) :=
  let emb : ↥S ↪ indexSet P J := ⟨Subtype.val, Subtype.val_injective⟩
  M.coeff.trans
    { toFun := fun c x =>
        let hx := Finset.mem_map.mp x.property
        castLabE A.lab hx.choose_spec.2
          ((eE hx.choose).symm
            ((data hx.choose).obstruction.coords (c ⟨hx.choose, hx.choose_spec.1⟩)))
      invFun := fun v a =>
        (data a.val).obstruction.coords.symm
          (eE a.val (v ⟨emb a.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩))
      left_inv := fun c => by
        funext a
        rcases a with ⟨a, ha⟩
        dsimp only
        set hmem := Finset.mem_map.mp (Finset.mem_map.mpr ⟨a, ha, rfl⟩ :
          emb a ∈ I.map emb)
        have hch : hmem.choose = a := Subtype.ext hmem.choose_spec.2
        have hval : castLabE A.lab hmem.choose_spec.2
            ((eE hmem.choose).symm ((data hmem.choose).obstruction.coords
              (c ⟨hmem.choose, hmem.choose_spec.1⟩))) =
          (eE a).symm ((data a).obstruction.coords (c ⟨a, ha⟩)) := by
          generalize hmem.choose_spec.1 = h1
          generalize hmem.choose_spec.2 = h2
          generalize hmem.choose = b at h1 h2 hch ⊢
          subst hch
          rfl
        rw [hval]
        simp
      right_inv := fun v => by
        funext x
        rcases x with ⟨x, hxmem⟩
        dsimp only
        set hmem := Finset.mem_map.mp hxmem
        have hstep : (data hmem.choose).obstruction.coords
            ((data hmem.choose).obstruction.coords.symm
              (eE hmem.choose (v ⟨emb hmem.choose,
                Finset.mem_map.mpr ⟨hmem.choose, hmem.choose_spec.1, rfl⟩⟩))) =
            eE hmem.choose (v ⟨emb hmem.choose,
              Finset.mem_map.mpr ⟨hmem.choose, hmem.choose_spec.1, rfl⟩⟩) := by
          simp
        rw [hstep, LinearEquiv.symm_apply_apply]
        generalize hmem.choose_spec.2 = h2
        generalize (Finset.mem_map.mpr ⟨hmem.choose, hmem.choose_spec.1, rfl⟩) = hm
        generalize emb hmem.choose = y at h2 hm ⊢
        subst h2
        rfl
      map_add' := fun c₁ c₂ => by
        funext x
        dsimp only
        simp [map_add]
      map_smul' := fun r c => by
        funext x
        dsimp only
        simp [map_smul] }

/-- **Pardon Prop. 9.2.6(iii) & Appendix B.13 complex orientation normalization** on the smooth
regular stratum of `GW.gwAtlas`: at every smooth regular point `y` over `x` in a chart `I`,
transporting the canonical complex orientation `o_C` of the complex-linear part
`D_v^ℂ = ½(D_v - J_Y ∘ D_v ∘ J_U)` along the straight-line homotopy `EL.FamilyDet.straight`
to `o_vert ∈ EL.fredholmOrientation D_v`, stabilizing by `Λ_E` via `EL.stabilizationChart`,
and pairing with a positively complex-oriented local chart `ψ` from `Sl.Comparison` yields the
exact sign `ε ∈ {+1, -1}` pinning `e (I.map emb) x y hfoot (orientationUnitGerm O θ x)`
(both scale and sign, while remaining invariant under gauge equivalence
`(O, e, θ) ↦ (O, a⁻¹ • e, a • θ)`). -/
def ComplexOrientationNormalized (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O)
    (θ : (HA.constantOpen (X := maps P J) (ModuleCat.of ℚ ℚ)).diagram ≅
      O.openModule.diagram)
    (atlas : GW.ThickeningAtlas) (S : Set (indexSet P J))
    (data : ↥S → GW.ThickeningDatum P.g P.n atlas J.toTameJ)
    (τ : ∀ I : Finset ↥S, TopologicalSpace (GW.GWSpace data P.homologyClass I))
    (hs : ∀ I : Finset ↥S, Small.{0} (GW.GWSpace data P.homologyClass I))
    (h : GW.ChartLaws data P.homologyClass hs τ)
    (hst : GW.ForgetStableStatement data P.homologyClass)
    (hb : GW.ForgetBijection hst)
    (hf : GW.FootLaws data P.homologyClass hs h hst hb)
    (hA : GW.AtlasLaws data P.homologyClass hs h
      (GW.gwFootprints data P.homologyClass hs h hst hb hf) (degree P))
    (hcompact : @CompactSpace _ (GW.chartTop data P.homologyClass hs τ ∅))
    (hcov : GW.Covering data P.homologyClass hst)
    (eE : ∀ α : ↥S, A.lab.E α.val ≃ₗ[ℝ] (GW.gwLabels data).E α)
    (φ : ∀ I : Finset ↥S,
      letI := GW.chartTop data P.homologyClass hs τ ∅
      haveI := hcompact
      haveI := h.t2 ∅
      let GWA := GW.gwAtlas data P.homologyClass hs h hst hb hf (degree P) hA hcov hcompact
      A.charts.space (I.map ⟨Subtype.val, Subtype.val_injective⟩) ≃ₜ GWA.charts.space I) : Prop :=
  let emb : ↥S ↪ indexSet P J := ⟨Subtype.val, Subtype.val_injective⟩
  ∀ (I : Finset ↥S) (x : maps P J) (y : A.Regular (I.map emb))
    (hfoot : GA.Foot A.transitions ∅ (I.map emb) y.val (A.base x))
    (hnotbd : y.val ∉ A.charts.bd (I.map emb)),
    let y_gw : GW.GWSpace data P.homologyClass I :=
      GW.chartPt data P.homologyClass hs I (φ I y.val)
    ∀ (a : GW.StableThickened J.toTameJ P.homologyClass (GW.FinFam data I)),
      a.classOf = y_gw → a.val.domain.curve.nodes = ∅ →
      ∃ (Sl : GW.Vertical.Slice a.val) (k : ℕ) (p : ℝ)
        (M : GW.Vertical.Model a.val k p) (b : GW.Vertical.Chart M),
        Sl.Assembled ∧ Sl.Moving b ∧
        let D_v : M.U →L[ℝ] M.Y :=
          (fderiv ℝ b.F b.center).comp (ContinuousLinearMap.inl ℝ M.U M.E)
        let Λ_E : M.E →ₗ[ℝ] M.Y :=
          (fderiv ℝ b.F b.center).toLinearMap.comp (LinearMap.inr ℝ M.U M.E)
        ∃ (J_U : M.U →L[ℝ] M.U) (J_Y : M.Y →L[ℝ] M.Y),
          (∀ v z, M.ξ (J_U v) z = J.toTameJ.ac.endo (a.val.u z) (M.ξ v z)) ∧
          (∀ w z u, M.η (J_Y w) z u =
            J.toTameJ.ac.endo (a.val.u (a.val.domain.curve.ν z)) (M.η w z u)) ∧
          let D_vC : M.U →L[ℝ] M.Y := (1 / 2 : ℝ) • (D_v - J_Y.comp (D_v.comp J_U))
          ∃ (hDv : EL.fredholmCondition D_v) (hDvC : EL.fredholmCondition D_vC)
            (hsurj : Function.Surjective (EL.stabilizedValue D_v Λ_E))
            (γ_path : Path (⟨D_vC, hDvC⟩ : EL.FamilyDet.Locus M.U M.Y) ⟨D_v, hDv⟩)
            (o_C : EL.fredholmOrientation D_vC) (o_vert : EL.fredholmOrientation D_v),
            (∀ t, (γ_path t).val = EL.FamilyDet.straight D_vC D_v t) ∧
            EL.FamilyDet.Lifted γ_path o_C o_vert ∧
            (letI : FiniteDimensional ℝ (EL.operatorKernel D_vC) := hDvC.2.1
             letI : FiniteDimensional ℝ (EL.operatorCokernel D_vC) := hDvC.2.2
             ∃ (J_ker : EL.operatorKernel D_vC →ₗ[ℝ] EL.operatorKernel D_vC)
               (J_coker : EL.operatorCokernel D_vC →ₗ[ℝ] EL.operatorCokernel D_vC),
               (∀ v, (J_ker v).val = J_U v.val) ∧
               (∀ w, J_coker ((LinearMap.range D_vC.toLinearMap).mkQ w) =
                 (LinearMap.range D_vC.toLinearMap).mkQ (J_Y w)) ∧
               ∀ (f_ker : EL.DetFrame.Frame (EL.operatorKernel D_vC))
                 (f_coker : EL.DetFrame.Frame (EL.operatorCokernel D_vC)),
                 IsComplexFrame J_ker f_ker → IsComplexFrame J_coker f_coker →
                 o_C.val ((EL.DetFrame.coord f_ker f_coker).symm 1) = 1) ∧
            letI : FiniteDimensional ℝ (EL.stabilizedKernel D_v Λ_E) :=
              EL.stabilized_finite D_v Λ_E hDv
            let m := GA.regDim A (I.map emb)
            let dB := Module.finrank ℝ (DM.BaseModel P.g (P.n + Sl.stab.ℓ))
            let K_inc : Submodule ℝ (EL.stabilizedKernel D_v Λ_E) :=
              { carrier := {w | ∀ i, M.ξ w.val.2 (Sl.stab.y i) ∈
                  Sl.stab.D.tangent (a.val.u (Sl.stab.y i))}
                zero_mem' := fun i => by simp
                add_mem' := fun {w₁ w₂} h₁ h₂ i => by
                  simpa using (Sl.stab.D.tangent (a.val.u (Sl.stab.y i))).add_mem (h₁ i) (h₂ i)
                smul_mem' := fun r {w} hw i => by
                  simpa using (Sl.stab.D.tangent (a.val.u (Sl.stab.y i))).smul_mem r (hw i) }
            ∃ (hdim : dB + Module.finrank ℝ K_inc = m)
              (f_B : EL.DetFrame.Frame (DM.BaseModel P.g (P.n + Sl.stab.ℓ)))
              (f_inc : EL.DetFrame.Frame K_inc)
              (f_K : EL.DetFrame.Frame (EL.stabilizedKernel D_v Λ_E))
              (f_E : EL.DetFrame.Frame M.E),
              IsComplexFrame
                ({ toFun := fun v => (Complex.I : ℂ) • v
                   map_add' := fun _ _ => smul_add _ _ _
                   map_smul' := fun r v => by
                     change (Complex.I : ℂ) • (r • v) = r • ((Complex.I : ℂ) • v)
                     rw [smul_comm] } :
                  DM.BaseModel P.g (P.n + Sl.stab.ℓ) →ₗ[ℝ] DM.BaseModel P.g (P.n + Sl.stab.ℓ))
                f_B ∧
              (∀ j : Fin (Module.finrank ℝ K_inc),
                f_K ⟨j.val, by
                  have hle : Module.finrank ℝ K_inc ≤
                      Module.finrank ℝ (EL.stabilizedKernel D_v Λ_E) :=
                    Submodule.finrank_le K_inc
                  omega⟩ = (f_inc j).val) ∧
              (∃ (rN : ℕ)
                (hrN : Module.finrank ℝ (EL.stabilizedKernel D_v Λ_E) =
                  Module.finrank ℝ K_inc + 2 * rN),
                ∀ kN : Fin rN, ∀ i : Fin Sl.stab.ℓ,
                  M.ξ (f_K ⟨Module.finrank ℝ K_inc + 2 * kN.val + 1, by omega⟩).val.2
                      (Sl.stab.y i) -
                    J.toTameJ.ac.endo (a.val.u (Sl.stab.y i))
                      (M.ξ (f_K ⟨Module.finrank ℝ K_inc + 2 * kN.val, by omega⟩).val.2
                        (Sl.stab.y i)) ∈
                    Sl.stab.D.tangent (a.val.u (Sl.stab.y i))) ∧
              ∃ (hcmp : Sl.center.IsModuliPoint Sl.input)
                (U_sl : Set Sl.Solutions) (V_sl : Set (GW.GWSpace data P.homologyClass I))
                (_hUo : IsOpen U_sl) (_hVo : @IsOpen _ (τ I) V_sl)
                (hc_sl : (⟨Sl.center, hcmp⟩ : Sl.Solutions) ∈ U_sl)
                (f_cmp : letI := τ I; ↥U_sl ≃ₜ ↥V_sl),
                (f_cmp ⟨⟨Sl.center, hcmp⟩, hc_sl⟩).val = y_gw ∧
                (∀ z : ↥U_sl, Sl.Same z.val (f_cmp z).val) ∧
                ∃ (ψ : C(EuclideanSpace ℝ (Fin m), A.Regular (I.map emb)))
                  (hψ0 : ψ 0 = y)
                  (hψ_maps : Set.MapsTo ψ ({0}ᶜ) ({y}ᶜ))
                  (κ_B : EuclideanSpace ℝ (Fin m) → DM.BaseModel P.g (P.n + Sl.stab.ℓ))
                  (κ_U : EuclideanSpace ℝ (Fin (Module.finrank ℝ K_inc)) → M.U)
                  (κ_E : EuclideanSpace ℝ (Fin (Module.finrank ℝ K_inc)) → M.E),
                  DifferentiableAt ℝ κ_B 0 ∧
                  DifferentiableAt ℝ κ_U 0 ∧
                  DifferentiableAt ℝ κ_E 0 ∧
                  (∀ j : Fin dB,
                    fderiv ℝ κ_B 0 (EuclideanSpace.basisFun (Fin m) ℝ ⟨j.val, by omega⟩) =
                      f_B j) ∧
                  (∀ j : Fin (Module.finrank ℝ K_inc),
                    fderiv ℝ κ_B 0 (EuclideanSpace.basisFun (Fin m) ℝ ⟨dB + j.val, by omega⟩) =
                      0) ∧
                  (∀ j : Fin (Module.finrank ℝ K_inc),
                    (fderiv ℝ κ_E 0 (EuclideanSpace.basisFun (Fin (Module.finrank ℝ K_inc)) ℝ j),
                     fderiv ℝ κ_U 0 (EuclideanSpace.basisFun (Fin (Module.finrank ℝ K_inc)) ℝ j)) =
                      (f_inc j).val.val) ∧
                  (∀ᶠ v in nhds (0 : EuclideanSpace ℝ (Fin m)),
                    ∃ hv : GW.chartPt data P.homologyClass hs I (φ I (ψ v).val) ∈ V_sl,
                      chartAt (DM.BaseModel P.g (P.n + Sl.stab.ℓ)) Sl.s
                        (f_cmp.symm ⟨GW.chartPt data P.homologyClass hs I (φ I (ψ v).val),
                          hv⟩).val.val.base = κ_B v) ∧
                  (∀ᶠ w in nhds (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ K_inc))),
                    let v : EuclideanSpace ℝ (Fin m) :=
                      (WithLp.equiv 2 (Fin m → ℝ)).symm fun idx =>
                        if hidx : dB ≤ idx.val then w ⟨idx.val - dB, by omega⟩ else 0
                    ∃ hv : GW.chartPt data P.homologyClass hs I (φ I (ψ v).val) ∈ V_sl,
                      let t_sl := (f_cmp.symm
                        ⟨GW.chartPt data P.homologyClass hs I (φ I (ψ v).val), hv⟩).val.val
                      ∃ htb : t_sl.base = Sl.s,
                        Sl.coeff t_sl.param = M.coeff (κ_E w) ∧
                        ∀ z, t_sl.map (htb.symm ▸ Sl.P.realise Sl.s (Sl.iso.hom z)) =
                          b.toCoordinates.exp (a.val.u z) (M.ξ (κ_U w) z)) ∧
                  let ε : ℤ :=
                    o_vert.val ((EL.stabilizationChart D_v Λ_E hDv hsurj).symm
                      ((EL.DetFrame.coord f_K f_E).symm 1))
                  ∃ (c_E : GA.ObsLine A.lab (I.map emb) ℚ)
                    (c_T : (HA.singularPair ℚ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m)))).homology m),
                    IsBasisLocalClass (EuclideanSpace.basisFun (Fin m) ℝ).toBasis c_T ∧
                    (∃ (hdimE : Module.finrank ℝ M.E = GA.dimE A.lab (I.map emb)),
                      IsBasisLocalClass
                        ((f_E.map (modelObsEquiv eE I M)).reindex (finCongr hdimE)) c_E) ∧
                    (eqToHom (GA.chartLine_of_not_bd A (I.map emb) y hnotbd ℚ)).hom
                      (e (I.map emb) x y hfoot (orientationUnitGerm O θ x) c_E) =
                      (ε : ℚ) •
                        (HomologicalComplex.homologyMap
                          (HA.pairMap ℚ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m)))
                            ({y}ᶜ : Set (A.Regular (I.map emb))) ψ hψ_maps) m).hom c_T

/-- Chart-by-chart equivariant realization of `A : ChartAtlas P J` by the GW07 implicit atlas
`GW.gwAtlas` built from a covering family `data : ↥S → GW.ThickeningDatum ...` on a covering
subset `S ⊆ indexSet P J`.  Checks equivariant spaces, group actions, coordinates, footprints,
regular loci, and footprint transition maps on every finite chart `I : Finset ↥S`. -/
def ChartMatchesGW (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (D : GW.GraphMetrics P.X.space)
    (atlas : GW.ThickeningAtlas) (S : Set (indexSet P J))
    (data : ↥S → GW.ThickeningDatum P.g P.n atlas J.toTameJ)
    (τ : ∀ I : Finset ↥S, TopologicalSpace (GW.GWSpace data P.homologyClass I))
    (hs : ∀ I : Finset ↥S, Small.{0} (GW.GWSpace data P.homologyClass I))
    (h : GW.ChartLaws data P.homologyClass hs τ)
    (hst : GW.ForgetStableStatement data P.homologyClass)
    (hb : GW.ForgetBijection hst)
    (hf : GW.FootLaws data P.homologyClass hs h hst hb)
    (hA : GW.AtlasLaws data P.homologyClass hs h
      (GW.gwFootprints data P.homologyClass hs h hst hb hf) (degree P))
    (hcompact : @CompactSpace _ (GW.chartTop data P.homologyClass hs τ ∅))
    (hcov : GW.Covering data P.homologyClass hst) : Prop :=
  letI := GW.chartTop data P.homologyClass hs τ ∅
  haveI := hcompact
  haveI := h.t2 ∅
  let GWA := GW.gwAtlas data P.homologyClass hs h hst hb hf (degree P) hA hcov hcompact
  let emb : ↥S ↪ indexSet P J := ⟨Subtype.val, Subtype.val_injective⟩
  GA.CoversBy A S ∧
  (∀ α : ↥S, MatchesThickeningDatum P J α.val.val (data α)) ∧
  (∀ I, GW.Vertical.TopologyFor D (τ I)) ∧
  GW.Vertical.RegularityPackage data P.homologyClass D ∧
  ∃ (eΓ : ∀ α : ↥S, A.lab.Γ α.val ≃* GWA.lab.Γ α)
    (eE : ∀ α : ↥S, A.lab.E α.val ≃ₗ[ℝ] GWA.lab.E α)
    (φ : ∀ I : Finset ↥S, A.charts.space (I.map emb) ≃ₜ GWA.charts.space I),
    (∀ (α : ↥S) (γ : A.lab.Γ α.val) (v : A.lab.E α.val),
      eE α (A.lab.ρ α.val γ v) = GWA.lab.ρ α (eΓ α γ) (eE α v)) ∧
    (∀ x : maps P J,
      GW.chartToStableMap data hs (GWA.base.symm (φ ∅ (A.base x))) =
        (equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)).symm x) ∧
    (∀ (I : Finset ↥S) (γ : GA.Gamma A.lab (I.map emb)) (y : A.charts.space (I.map emb)),
      φ I (A.charts.act (I.map emb) γ y) =
        GWA.charts.act I
          (fun a : ↥I => eΓ a.val (γ ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩))
          (φ I y)) ∧
    (∀ (I : Finset ↥S) (a : ↥I) (y : A.charts.space (I.map emb)),
      eE a.val (A.charts.coord (I.map emb)
          ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩ y) =
        GWA.charts.coord I a (φ I y)) ∧
    (∀ (I K : Finset ↥S), I ⊆ K →
      φ I '' A.charts.foot (I.map emb) (K.map emb) = GWA.charts.foot I K) ∧
    (∀ (I : Finset ↥S), φ I '' A.charts.reg (I.map emb) = GWA.charts.reg I) ∧
    (∀ (I K : Finset ↥S) (hIK : I ⊆ K)
      (y : ↥(GA.extraZero A.charts (I.map emb) (K.map emb)))
      (y' : ↥(GA.extraZero GWA.charts I K)),
      φ K y.val = y'.val →
        φ I (A.transitions.psi (I.map emb) (K.map emb) (Finset.map_subset_map.mpr hIK) y).val =
          (GWA.transitions.psi I K hIK y').val)

/-- **Proposition 9.2.6**: `θ : ℚ_M ≅ O.openModule` is the canonical global orientation
trivialization of `O` compatible with the chart identifications `e` and normalized by the
canonical complex orientation extension (`GW.Vertical.OpenOriented` / `canonicalExtension`
from `smoothPart`) on every regular chart of the GW07 atlas realization of `A`. -/
def IsCanonicalComplexOrientation (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O)
    (θ : (HA.constantOpen (X := maps P J) (ModuleCat.of ℚ ℚ)).diagram ≅
      O.openModule.diagram) : Prop :=
  GA.CompatibleIdentification A ℚ O e ∧
  GA.IsOrientation A ℚ O ∧
  ∃ (D : GW.GraphMetrics P.X.space)
    (hD : DM.BasisLaws (GW.gromovBasis (J := J.toTameJ) (β := P.homologyClass)
      (g := P.g) (n := P.n) D)),
    GW.GromovTests D J.toTameJ P.homologyClass P.g P.n ∧
    TautologicalStatement P J D hD ∧
    GW.FirstChernNumber J.toTameJ P.homologyClass (cOnePair P) ∧
    ∃ (atlas : GW.ThickeningAtlas) (S : Set (indexSet P J))
      (data : ↥S → GW.ThickeningDatum P.g P.n atlas J.toTameJ)
      (τ : ∀ I : Finset ↥S, TopologicalSpace (GW.GWSpace data P.homologyClass I))
      (hs : ∀ I : Finset ↥S, Small.{0} (GW.GWSpace data P.homologyClass I))
      (h : GW.ChartLaws data P.homologyClass hs τ)
      (hst : GW.ForgetStableStatement data P.homologyClass)
      (hb : GW.ForgetBijection hst)
      (hf : GW.FootLaws data P.homologyClass hs h hst hb)
      (hA : GW.AtlasLaws data P.homologyClass hs h
        (GW.gwFootprints data P.homologyClass hs h hst hb hf) (degree P))
      (hcompact : @CompactSpace _ (GW.chartTop data P.homologyClass hs τ ∅))
      (hcov : GW.Covering data P.homologyClass hst),
      letI := GW.chartTop data P.homologyClass hs τ ∅
      haveI := hcompact
      haveI := h.t2 ∅
      let GWA := GW.gwAtlas data P.homologyClass hs h hst hb hf (degree P) hA hcov hcompact
      let emb : ↥S ↪ indexSet P J := ⟨Subtype.val, Subtype.val_injective⟩
      atlas.Holomorphic ∧
      GA.CoversBy A S ∧
      (∀ α : ↥S, MatchesThickeningDatum P J α.val.val (data α)) ∧
      (∀ I, GW.Vertical.TopologyFor D (τ I)) ∧
      GW.Vertical.RegularityPackage data P.homologyClass D ∧
      (∀ I : Finset ↥S, GW.Vertical.OpenOriented (τ I) (cOnePair P)) ∧
      (∀ (x : maps P J) (U : Opens (maps P J)) (hx : x ∈ U),
        θ.hom.app (op U) ≫ HA.openGerm O.openModule U x hx ≠ 0) ∧
      ∃ (eΓ : ∀ α : ↥S, A.lab.Γ α.val ≃* GWA.lab.Γ α)
        (eE : ∀ α : ↥S, A.lab.E α.val ≃ₗ[ℝ] GWA.lab.E α)
        (φ : ∀ I : Finset ↥S, A.charts.space (I.map emb) ≃ₜ GWA.charts.space I),
        MatchesGWData P J A atlas S data τ hs h hst hb hf hA hcompact hcov eΓ eE φ ∧
        ComplexOrientationNormalized P J A O e θ atlas S data τ hs h hst hb hf hA
          hcompact hcov eE φ

/-- Full geometric realization of `A : ChartAtlas P J` and `(O, e)` by the GW07 implicit
atlas of §9.2 and Prop. 9.2.6's canonical complex orientation identification. -/
def atlasRealization (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O) : Prop :=
  A.Boundaryless ∧
  ∃ θ : (HA.constantOpen (X := maps P J) (ModuleCat.of ℚ ℚ)).diagram ≅
      O.openModule.diagram,
    IsCanonicalComplexOrientation P J A O e θ

/-! ### Natural singular-to-Steenrod map on `destination P` -/

/-- Canonical isomorphism from `Output P` to ordinary rational singular homology
`VFC.HQ (degree P).toNat (destination P)` when `DMspace P.g P.n` is nonempty and
`degree P ≥ 0`. -/
def outputToSingular (P : Input) (hdm : Nonempty (DMspace P.g P.n)) (hd : 0 ≤ degree P) :
    Output P ≃ₗ[ℚ] VFC.HQ (degree P).toNat (destination P) :=
  let Y := TopCat.of (↥(DMspace P.g P.n) × (Fin P.n → P.X.space))
  let K := (HA.singularFunctor ℚ).obj Y
  have hdeg : (chainIndex 0).f (degree P).toNat = -(degree P) := by
    change (0 : ℤ) - ((degree P).toNat : ℤ) = -(degree P)
    omega
  let iso1 : ((chainRegrade 0).obj K).homology (-(degree P)) ≅ K.homology (degree P).toNat :=
    K.extendHomologyIso (chainIndex 0) hdeg
  let iso2 : K.homology (degree P).toNat ≅
      ((HA.singularFunctor ℚ).obj (destination P)).homology (degree P).toNat :=
    eqToIso (congrArg (fun Z => ((HA.singularFunctor ℚ).obj Z).homology (degree P).toNat)
      (destination_eq P hdm).symm)
  let e : Output P ≅ VFC.HQ (degree P).toNat (destination P) := iso1 ≪≫ iso2
  LinearEquiv.ofLinear e.hom.hom e.inv.hom
    (congrArg ModuleCat.Hom.hom e.inv_hom_id)
    (congrArg ModuleCat.Hom.hom e.hom_inv_id)

/-- The graph of the natural singular-to-Steenrod comparison `(5.0.1)` on `destination P`:
when `DMspace P.g P.n` is nonempty and `degree P ≥ 0`, `z` matches `c` iff every closed
partition nerve equation `SA.Shadow.Matches` holds; in negative degrees or empty `DMspace`
both sides vanish (`z = 0`). -/
def SingularMatchesSteenrod (P : Input) (c : Output P)
    (z : ImplicitAtlas.Full.SA.SteenrodH ℚ (destination P) (degree P)) : Prop :=
  if hdm : Nonempty (DMspace P.g P.n) then
    if hd : 0 ≤ degree P then
      let z' : ImplicitAtlas.Full.SA.SteenrodH ℚ (destination P) ((degree P).toNat : ℤ) :=
        cast (by rw [Int.toNat_of_nonneg hd]) z
      ImplicitAtlas.Full.SA.Shadow.Matches (degree P).toNat z'
        (outputToSingular P hdm hd c)
    else
      z = 0
  else
    z = 0

/-- The natural singular-to-Steenrod map `H_d(M̄_{g,n} × Xⁿ; ℚ) → H_d^{St}(M̄_{g,n} × Xⁿ; ℚ)`
pinned down by `SA.Shadow.Matches` (5.0.1), with no arbitrary linear comparison choice. -/
def singularImage (P : Input) (c : Output P) :
    ImplicitAtlas.Full.SA.SteenrodH ℚ (destination P) (degree P) :=
  if h : ∃! z, SingularMatchesSteenrod P c z then h.choose else 0

/-! ### Finite CW pairing and actual Čech pullback (`pullTest`) -/

/-- The canonical compact stalk germ of `u(1)` at `x : X` in `HA.alphaToCompact G`. -/
def canonicalCompactGerm {X : Type} [TopologicalSpace X] (G : HA.OpenModule ℚ X)
    (u : (HA.constantOpen (X := X) (ModuleCat.of ℚ ℚ)).Hom G) (x : X) :
    ↥(HA.compactStalk (HA.alphaToCompact G) x) :=
  (HA.aroundι G ⊤ ⟨{x}, isCompact_singleton⟩ (Set.subset_univ _)).hom
    ((u.app (op ⊤)).hom
      (((HA.toConstantOpen (X := X) (ModuleCat.of ℚ ℚ)).app (op ⊤)).hom (1 : ℚ)))

/-- Compatibility of a `ChangeTrivialization` from a `DualSetup (HA.alphaToCompact G) ℚ`
with the constant-coefficient dual induced by `u : ℚ_X ⟶ G`: on every piece `v` of every
common refinement `T`, every `x ∈ closure v`, and every local dual coordinate `m`, the
transport map `chg.map T` agrees with evaluating `SA.germPair` on `canonicalCompactGerm G u x`.
This pins `chg` uniquely to the dual of `u` (eliminating arbitrary scaling freedom). -/
def ChangeTrivializationCompatible {X : Type} [TopologicalSpace X] (G : HA.OpenModule ℚ X)
    (u : (HA.constantOpen (X := X) (ModuleCat.of ℚ ℚ)).Hom G)
    (S : ImplicitAtlas.Full.SA.DualSetup (HA.alphaToCompact G) (ModuleCat.of ℚ ℚ))
    (chg : ImplicitAtlas.Full.SA.ChangeTrivialization ℚ S.B
      (ImplicitAtlas.Full.SA.constantAdaptation ℚ X (ModuleCat.of ℚ ℚ))) : Prop :=
  let C_const := ImplicitAtlas.Full.SA.constantAdaptation ℚ X (ModuleCat.of ℚ ℚ)
  ∀ (T : ImplicitAtlas.Full.SA.AdaptedPartition.CommonRefinements ℚ S.B C_const)
    (v : ↥T.val.parts) (x : X) (hx : x ∈ closure v.val)
    (m : ↥(S.B.model (S.B.key
      (ImplicitAtlas.Full.SA.AdaptedPartition.toLeft ℚ S.B C_const T) v))),
    ((chg.map T).app v).hom m =
      ImplicitAtlas.Full.SA.germPair (HA.alphaToCompact G) (ModuleCat.of ℚ ℚ)
        S.B S.θ S.ev
        (S.B.key (ImplicitAtlas.Full.SA.AdaptedPartition.toLeft ℚ S.B C_const T) v)
        x (S.B.incl (ImplicitAtlas.Full.SA.AdaptedPartition.toLeft ℚ S.B C_const T) v hx)
        m (canonicalCompactGerm G u x)

/-- Convert a finite compact cover `U : SA.RigidCech.CompactFamily Y` into a `CompactCover`. -/
def compactCoverOfFamily {Y : Type} [TopologicalSpace Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) : CompactCover Y U.size where
  piece := U.member
  cover := U.covers

theorem compactCoverOfFamily_overlap {Y : Type} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) (S : Finset (Fin U.size)) :
    (compactCoverOfFamily U).overlap S = U.faces.atSet S :=
  Subtype.ext (Set.ext fun x => (U.exactFace S x).symm)

private def rigidFaceIso (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) (S : Finset (Fin U.size)) :
    (ImplicitAtlas.Full.SA.RigidCech.system
      (ImplicitAtlas.Full.SA.RigidCech.compactValue
        (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).obj S ≅
      (GW.constRationalComplex Y).obj ((compactCoverOfFamily U).overlap S) :=
  eqToIso (congrArg (GW.constRationalComplex Y).obj (compactCoverOfFamily_overlap U S).symm)

private theorem rigidFaceIso_natural (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) (S T : Finset (Fin U.size))
    (h : S ⊆ T) :
    (ImplicitAtlas.Full.SA.RigidCech.system
      (ImplicitAtlas.Full.SA.RigidCech.compactValue
        (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).map S T h ≫
      (rigidFaceIso Y U T).hom =
    (rigidFaceIso Y U S).hom ≫
      HA.CompactCech.compactFaceRes (compactCoverOfFamily U) (GW.constRationalComplex Y) S T h := by
  have hS := compactCoverOfFamily_overlap U S
  have hT := compactCoverOfFamily_overlap U T
  dsimp only [rigidFaceIso, ImplicitAtlas.Full.SA.RigidCech.system,
    ImplicitAtlas.Full.SA.RigidCech.compactValue, HA.CompactCech.compactFaceRes]
  generalize_proofs p1 p2 p3 p4
  revert p1 p2 p3 p4 hS hT
  generalize (compactCoverOfFamily U).overlap S = KS
  generalize (compactCoverOfFamily U).overlap T = KT
  intro p1 p2 p3 p4 hS hT
  subst p1
  subst p2
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
  rfl

private def rigidColMap (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) (p : ℕ) (i : ℤ) :
    (ImplicitAtlas.Full.SA.RigidCech.system
      (ImplicitAtlas.Full.SA.RigidCech.compactValue
        (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).Column p i →ₗ[ℚ]
    HA.CompactCech.CechColumn (compactCoverOfFamily U) (GW.constRationalComplex Y) p i where
  toFun x T := (rigidFaceIso Y U T.val).hom.f i (x T)
  map_add' x y := by funext T; exact map_add _ _ _
  map_smul' r x := by funext T; exact map_smul _ _ _

private theorem rigidColMap_horizontal (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) (p : ℕ) (i : ℤ)
    (x : (ImplicitAtlas.Full.SA.RigidCech.system
      (ImplicitAtlas.Full.SA.RigidCech.compactValue
        (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).Column p i) :
    rigidColMap Y U (p + 1) i
      ((ImplicitAtlas.Full.SA.RigidCech.system
        (ImplicitAtlas.Full.SA.RigidCech.compactValue
          (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).horizontal p i x) =
    HA.CompactCech.cechHorizontal (compactCoverOfFamily U) (GW.constRationalComplex Y) p i
      (rigidColMap Y U p i x) := by
  funext T
  simp only [rigidColMap, ImplicitAtlas.Full.SA.FaceSystem.horizontal,
    HA.CompactCech.cechHorizontal, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have hnat := congrArg
    (fun φ => φ.f i
      (x ⟨T.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩))
    (rigidFaceIso_natural Y U (T.val.erase a.val) T.val (Finset.erase_subset _ _))
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hnat
  have hsub : ∀ {d₁ d₂ : DecidableEq (Fin U.size)}
      (h₁ : (@Finset.erase _ d₁ T.val a.val).card = p + 1)
      (h₂ : (@Finset.erase _ d₂ T.val a.val).card = p + 1)
      (hs₁ : @Finset.erase _ d₁ T.val a.val ⊆ T.val)
      (hs₂ : @Finset.erase _ d₂ T.val a.val ⊆ T.val),
      ((ImplicitAtlas.Full.SA.RigidCech.system
        (ImplicitAtlas.Full.SA.RigidCech.compactValue
          (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).map
          (@Finset.erase _ d₁ T.val a.val) T.val hs₁).f i (x ⟨@Finset.erase _ d₁ T.val a.val, h₁⟩) =
      ((ImplicitAtlas.Full.SA.RigidCech.system
        (ImplicitAtlas.Full.SA.RigidCech.compactValue
          (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).map
          (@Finset.erase _ d₂ T.val a.val) T.val hs₂).f i (x ⟨@Finset.erase _ d₂ T.val a.val, h₂⟩) := by
    intro d₁ d₂ h₁ h₂ hs₁ hs₂
    cases Subsingleton.elim d₁ d₂
    rfl
  convert hnat
  exact hsub _ _ _ _

private theorem rigidColMap_vertical (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) (p : ℕ) (i j : ℤ)
    (x : (ImplicitAtlas.Full.SA.RigidCech.system
      (ImplicitAtlas.Full.SA.RigidCech.compactValue
        (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).Column p i)
    (T : {T : Finset (Fin U.size) // T.card = p + 1}) :
    rigidColMap Y U p j
      ((ImplicitAtlas.Full.SA.RigidCech.system
        (ImplicitAtlas.Full.SA.RigidCech.compactValue
          (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).vertical p i j x) T =
    ((-1 : ℚ) ^ p) • ((GW.constRationalComplex Y).obj ((compactCoverOfFamily U).overlap T.val)).d i j
      (rigidColMap Y U p i x T) := by
  simp only [rigidColMap, ImplicitAtlas.Full.SA.FaceSystem.vertical, LinearMap.coe_mk,
    AddHom.coe_mk, map_smul]
  congr 1
  exact (ConcreteCategory.congr_hom ((rigidFaceIso Y U T.val).hom.comm i j) (x T)).symm

private def rigidGradedMap (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) (q : ℤ) :
    (ImplicitAtlas.Full.SA.RigidCech.system
      (ImplicitAtlas.Full.SA.RigidCech.compactValue
        (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).Cochains q →ₗ[ℚ]
    HA.CompactCech.CechGraded (compactCoverOfFamily U) (GW.constRationalComplex Y) q :=
  DirectSum.toModule ℚ ℕ _ fun p =>
    LinearMap.pi fun p' =>
      if h : p' = p then
        (h ▸ rigidColMap Y U p (q - (p : ℤ)))
      else
        0

private theorem rigidGradedMap_lof (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) (q : ℤ) (p p' : ℕ)
    (x : (ImplicitAtlas.Full.SA.RigidCech.system
      (ImplicitAtlas.Full.SA.RigidCech.compactValue
        (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).Column p
      (q - (p : ℤ))) :
    rigidGradedMap Y U q (DirectSum.lof ℚ ℕ _ p x) p' =
      if h : p' = p then (h ▸ rigidColMap Y U p (q - (p : ℤ)) x) else 0 := by
  unfold rigidGradedMap
  rw [DirectSum.toModule_lof]
  simp only [LinearMap.pi_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Canonical cochain morphism from the `SA.RigidCech` total complex of a finite compact cover
`U : SA.RigidCech.CompactFamily Y` to the `HA.CompactCech` total complex of
`compactCoverOfFamily U` (both with `GW.constRationalComplex Y` coefficients). -/
def rigidFamilyToCompactTotal (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y) :
    (ImplicitAtlas.Full.SA.RigidCech.system
      (ImplicitAtlas.Full.SA.RigidCech.compactValue
        (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces).total ⟶
    HA.CompactCech.compactTotal (compactCoverOfFamily U) (GW.constRationalComplex Y) :=
  let A := ImplicitAtlas.Full.SA.RigidCech.system
    (ImplicitAtlas.Full.SA.RigidCech.compactValue
      (ImplicitAtlas.Full.SA.RigidCech.singleK (GW.constCompact Y))) U.faces
  let C := compactCoverOfFamily U
  let F := GW.constRationalComplex Y
  CochainComplex.ofHom
    (fun q => ModuleCat.of ℚ (A.Cochains q))
    (fun q => ModuleCat.ofHom (A.cechD q))
    (fun q => ModuleCat.hom_ext (LinearMap.ext fun x => A.cechD_sq q x))
    (fun q => ModuleCat.of ℚ (HA.CompactCech.CechGraded C F q))
    (fun q => ModuleCat.ofHom (HA.CompactCech.cechD C F q))
    (HA.CompactCech.cechD_comp_zero F C)
    (fun q => ModuleCat.ofHom (rigidGradedMap Y U q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change HA.CompactCech.cechD C F q (rigidGradedMap Y U q x) =
        rigidGradedMap Y U (q + 1) (A.cechD q x)
      symm
      induction x using DirectSum.induction_on with
      | H_zero => simp
      | H_plus x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | H_basic p x =>
        rw [← DirectSum.lof_eq_of ℚ, A.cechD_lof, map_add]
        funext p'
        rw [Pi.add_apply, rigidGradedMap_lof, rigidGradedMap_lof]
        cases p' with
        | zero =>
          funext T
          rw [HA.CompactCech.cechD_zero]
          have hne : (0 : ℕ) ≠ p + 1 := Nat.zero_ne_add_one p
          rw [dif_neg hne, Pi.add_apply, Pi.zero_apply]
          by_cases hp : p = 0
          · subst hp
            rw [dif_pos rfl, rigidGradedMap_lof, dif_pos rfl]
            simpa using rigidColMap_vertical Y U 0 (q - (0 : ℕ)) (q + 1 - (0 : ℕ)) x T
          · have hp' : (0 : ℕ) ≠ p := Ne.symm hp
            rw [dif_neg hp', rigidGradedMap_lof, dif_neg hp']
            simp
        | succ p' =>
          have hcast0 : ∀ {i j : ℤ} (h : i = j),
              cast (congrArg (HA.CompactCech.CechColumn C F (p' + 1)) h)
                (0 : HA.CompactCech.CechColumn C F (p' + 1) i) = 0 := by
            intro i j h; subst h; rfl
          rw [HA.CompactCech.cechD_succ]
          by_cases h1 : p' + 1 = p + 1
          · have hp' : p' = p := Nat.succ.inj h1
            subst hp'
            have hne : p' + 1 ≠ p' := Nat.succ_ne_self p'
            rw [dif_pos rfl, dif_neg hne, add_zero, rigidGradedMap_lof, dif_pos rfl,
              rigidGradedMap_lof, dif_neg hne]
            have hzero : (fun (T : {T : Finset (Fin U.size) // T.card = p' + 1 + 1}) =>
                ((-1 : ℚ) ^ (p' + 1)) •
                (F.obj (C.overlap T.val)).d (q - ((p' + 1 : ℕ) : ℤ))
                  (q + 1 - ((p' + 1 : ℕ) : ℤ))
                  ((0 : HA.CompactCech.CechColumn C F (p' + 1) (q - ((p' + 1 : ℕ) : ℤ))) T)) = 0 := by
              funext T; simp
            rw [hzero, add_zero]
            have heq : q - (p' : ℤ) = q + 1 - ((p' + 1 : ℕ) : ℤ) := by omega
            have hstep : rigidColMap Y U (p' + 1) (q + 1 - ((p' + 1 : ℕ) : ℤ))
                (A.hStep p' heq x) =
              cast (congrArg (HA.CompactCech.CechColumn C F (p' + 1)) heq)
                (HA.CompactCech.cechHorizontal C F p' (q - (p' : ℤ))
                  (rigidColMap Y U p' (q - (p' : ℤ)) x)) := by
              generalize hj : q + 1 - ((p' + 1 : ℕ) : ℤ) = j at heq ⊢
              subst heq
              exact rigidColMap_horizontal Y U p' (q - (p' : ℤ)) x
            exact hstep
          · by_cases h2 : p' + 1 = p
            · subst h2
              have hne : p' ≠ p' + 1 := (Nat.succ_ne_self p').symm
              rw [dif_neg h1, dif_pos rfl, zero_add, rigidGradedMap_lof, dif_neg hne,
                rigidGradedMap_lof, dif_pos rfl]
              have hhor0 : cast (congrArg (HA.CompactCech.CechColumn C F (p' + 1))
                  (show q - (p' : ℤ) = q + 1 - ((p' + 1 : ℕ) : ℤ) by omega))
                  (HA.CompactCech.cechHorizontal C F p' (q - (p' : ℤ)) 0) = 0 := by
                rw [map_zero, hcast0 (by omega)]
              rw [hhor0, zero_add]
              funext T
              exact rigidColMap_vertical Y U (p' + 1) (q - ((p' + 1 : ℕ) : ℤ))
                (q + 1 - ((p' + 1 : ℕ) : ℤ)) x T
            · have hne : p' ≠ p := fun h => h1 (congrArg Nat.succ h)
              rw [dif_neg h1, dif_neg h2, add_zero, rigidGradedMap_lof, dif_neg hne,
                rigidGradedMap_lof, dif_neg h2]
              have hhor0 : cast (congrArg (HA.CompactCech.CechColumn C F (p' + 1))
                  (show q - (p' : ℤ) = q + 1 - ((p' + 1 : ℕ) : ℤ) by omega))
                  (HA.CompactCech.cechHorizontal C F p' (q - (p' : ℤ)) 0) = 0 := by
                rw [map_zero, hcast0 (by omega)]
              have hver0 : (fun (T : {T : Finset (Fin U.size) // T.card = p' + 1 + 1}) =>
                  ((-1 : ℚ) ^ (p' + 1)) •
                  (F.obj (C.overlap T.val)).d (q - ((p' + 1 : ℕ) : ℤ))
                    (q + 1 - ((p' + 1 : ℕ) : ℤ))
                    ((0 : HA.CompactCech.CechColumn C F (p' + 1) (q - ((p' + 1 : ℕ) : ℤ))) T)) = 0 := by
                funext T; simp
              rw [hhor0, hver0, add_zero])

/-- The canonical pairing between rational compact Čech cohomology
`Ȟ^d(Y; ℚ)` and Steenrod homology `H_d^{St}(Y; ℚ)` on `Y = destination P` via
SA05's derived duality (Lemma A.9.12, `DR.projectDerivedDual`) and SA03/SA04W's
constant-coefficient model (`SA.ConstantModelStatement`, `SA.RigidCech.compactComparison`). -/
def CechPairsWithSteenrod (P : Input)
    [CompactSpace (destination P)] [T2Space (destination P)]
    (α : HA.compactCechH (GW.constRationalComplex (destination P)) (degree P))
    (z : ImplicitAtlas.Full.SA.SteenrodH ℚ (destination P) (degree P)) (val : ℚ) : Prop :=
  let Y := destination P
  let F : HA.CompactModule ℚ Y :=
    HA.alphaToCompact (HA.constantOpen (X := Y) (ModuleCat.of ℚ ℚ))
  let C_const := ImplicitAtlas.Full.SA.constantAdaptation ℚ Y (ModuleCat.of ℚ ℚ)
  ∃ (S : ImplicitAtlas.Full.SA.DualSetup F (ModuleCat.of ℚ ℚ))
    (Θ : ImplicitAtlas.Full.SA.localSteenrod ℚ S.B ≅
      DR.derivedDual (ImplicitAtlas.Full.SA.complex917 S.B S.frames) (ModuleCat.of ℚ ℚ))
    (lam : ImplicitAtlas.Full.SA.complex917 S.B S.frames ⟶
      ImplicitAtlas.Full.SA.thickColim (ImplicitAtlas.Full.SA.RigidCech.singleK F))
    (hproj : DR.isKProjective (ImplicitAtlas.Full.SA.complex917 S.B S.frames))
    (hqi : HA.isQuasiIso (lam ≫ ImplicitAtlas.Full.SA.alpha
      (ImplicitAtlas.Full.SA.RigidCech.singleK F)))
    (z_loc : ImplicitAtlas.Full.SA.localSteenrodH ℚ S.B (degree P))
    (chg : ImplicitAtlas.Full.SA.ChangeTrivialization ℚ S.B C_const)
    (e_const : ImplicitAtlas.Full.SA.InverseComplex.Hom
      (ImplicitAtlas.Full.SA.localNerveSystem ℚ C_const)
      ((ImplicitAtlas.Full.SA.nerveSystem ℚ Y).reindex C_const.forget))
    (α_rig : (ImplicitAtlas.Full.SA.RigidCech.kCech
      (ImplicitAtlas.Full.SA.RigidCech.singleK F)).homology (degree P)),
    ImplicitAtlas.Full.SA.IsChainDuality S Θ.hom ∧
    ImplicitAtlas.Full.SA.IsResolution S lam ∧
    ChangeTrivializationCompatible (HA.constantOpen (X := Y) (ModuleCat.of ℚ ℚ))
      (𝟙 (HA.constantOpen (X := Y) (ModuleCat.of ℚ ℚ)).diagram) S chg ∧
    (∀ (p : ℕ) (Q : C_const.Refines) (T : ImplicitAtlas.Full.SA.nerveFaces Q.val (p + 1)) (r : ℚ),
      ImplicitAtlas.Full.SA.nerveCoordinates ℚ Q.val (p + 1)
        ((e_const.app Q).f (Int.negSucc p)
          (DirectSum.lof ℚ (ImplicitAtlas.Full.SA.nerveFaces Q.val (p + 1))
            (fun T' => ↥((C_const.transport Q).fiber
              (ImplicitAtlas.Full.SA.transportMin T'))) T r)) =
        r • Finsupp.single T (1 : ℚ)) ∧
    HomologicalComplex.homologyMap
      (chg.roof ℚ ≫ ImplicitAtlas.Full.SA.InverseComplex.alongMap _
        (OrderHom.id)
        (e_const.reindex (ImplicitAtlas.Full.SA.AdaptedPartition.toRight ℚ S.B C_const)))
      (-(degree P)) z_loc =
      HomologicalComplex.homologyMap
        (ImplicitAtlas.Full.SA.limitRestriction (ImplicitAtlas.Full.SA.nerveSystem ℚ Y)
          (C_const.forget.comp (ImplicitAtlas.Full.SA.AdaptedPartition.toRight ℚ S.B C_const)))
        (-(degree P)) z ∧
    (∃ (a : ImplicitAtlas.Full.SA.RigidCech.compactLeg
        (ImplicitAtlas.Full.SA.RigidCech.singleK F) (degree P)),
      ImplicitAtlas.Full.SA.RigidCech.compactComparison
        (ImplicitAtlas.Full.SA.RigidCech.singleK F) (fun _ => True) (degree P) a ∧
      (∃ (U : ImplicitAtlas.Full.SA.RigidCech.CompactFamily Y)
        (u : (ImplicitAtlas.Full.SA.RigidCech.system
          (ImplicitAtlas.Full.SA.RigidCech.compactValue
            (ImplicitAtlas.Full.SA.RigidCech.singleK F)) U.faces).total.homology (degree P)),
        a U u = α_rig ∧
        (HA.CompactCech.refinementRelations (GW.constRationalComplex Y) (degree P)).mkQ
          (HA.CompactCech.coverIn (GW.constRationalComplex Y) (degree P)
            (compactCoverOfFamily U)
            (HomologicalComplex.homologyMap (rigidFamilyToCompactTotal Y U) (degree P) u)) =
          α)) ∧
    DR.projectDerivedDual
      (⟨ImplicitAtlas.Full.SA.complex917 S.B S.frames, hproj,
        lam ≫ ImplicitAtlas.Full.SA.alpha (ImplicitAtlas.Full.SA.RigidCech.singleK F), hqi⟩ :
        DR.Model (ImplicitAtlas.Full.SA.RigidCech.kCech
          (ImplicitAtlas.Full.SA.RigidCech.singleK F)))
      (ModuleCat.of ℚ ℚ) (degree P)
      (HomologicalComplex.homologyMap Θ.hom (-(degree P)) z_loc) α_rig = val

/-- A rational Čech cohomology class `α ∈ Ȟ^d(destination P; ℚ)` represents the linear
functional `η : Output P →ₗ[ℚ] ℚ` via the finite-CW pairing on `destination P`. -/
def CechRepresentsFunctional (P : Input)
    [CompactSpace (destination P)] [T2Space (destination P)]
    (α : HA.compactCechH (GW.constRationalComplex (destination P)) (degree P))
    (η : Output P →ₗ[ℚ] ℚ) : Prop :=
  ImplicitAtlas.Full.SA.IsFiniteCWComplex (destination P) ∧
  ∀ (c : Output P) (z : ImplicitAtlas.Full.SA.SteenrodH ℚ (destination P) (degree P)),
    SingularMatchesSteenrod P c z → CechPairsWithSteenrod P α z (η c)

/-- The unique rational Čech cohomology class on `destination P` representing
`η : Output P →ₗ[ℚ] ℚ` under the finite-CW pairing. -/
def cechOfFunctional (P : Input)
    [CompactSpace (destination P)] [T2Space (destination P)]
    (η : Output P →ₗ[ℚ] ℚ) :
    HA.compactCechH (GW.constRationalComplex (destination P)) (degree P) :=
  if h : ∃! α, CechRepresentsFunctional P α η then h.choose else 0

/-- **Definition 9.3.1 (actual Čech pullback of a rational homology dual functional)**:
converts `η : Output P →ₗ[ℚ] ℚ` to its finite-CW Čech cohomology class `cechOfFunctional P η`,
then applies `GW.actualPullback` along the **passed-in continuous map** `f : C(maps P J, destination P)`
and Prop. 9.2.6's canonical orientation trivialization `θ : ℚ_M ≅ O.openModule`. -/
def pullTest (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O)
    (f : C(maps P J, destination P)) (η : Output P →ₗ[ℚ] ℚ) :
    SourceCech P J A O :=
  if hY : Nonempty (CompactSpace (destination P)) ∧ Nonempty (T2Space (destination P)) then
    letI : CompactSpace (destination P) := hY.1.some
    letI : T2Space (destination P) := hY.2.some
    if hB : A.boundary = ∅ then
      if hθ : ∃ θ : (HA.constantOpen (X := maps P J) (ModuleCat.of ℚ ℚ)).diagram ≅
          O.openModule.diagram, IsCanonicalComplexOrientation P J A O e θ then
        GW.actualPullback f O hB hθ.choose.hom (degree P) (cechOfFunctional P η)
      else 0
    else 0
  else 0

/-! ### Absolute Steenrod lift criterion (`realizesLift`, SA05 Def. 5.4.2) -/

/-- **Definition 5.4.2 (SA05 `[s_*]` derived duality)**: `z ∈ H_d^{St}(M̄^β_{g,n}(X); ℚ)`
is the absolute Steenrod homology lift of the same virtual fundamental class functional `v`
on a boundaryless atlas `A` with canonical complex orientation trivialization `θ`:
on a finite covering subatlas `A_S`, there is a `VirtualInput I` and `VirtualResolution W`
whose `[s_*]` class `z_rel` (`SA.IsVirtualClass W z_rel`) projects to `v` via
`SA.ProjectionStatement W` and `VA.finiteFormula` with the same `(u, j, τ)`, lifts to an
absolute local class `z_loc` (since `A.boundary = ∅`), and corresponds to `z` under the
constant-coefficient comparison induced by `θ`. -/
def realizesLift (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O)
    (v : SourceCech P J A O →ₗ[ℚ] ℚ)
    (z : ImplicitAtlas.Full.SA.SteenrodH ℚ (maps P J) (degree P)) : Prop :=
  ∃ (hbd : A.boundary = ∅)
    (θ : (HA.constantOpen (X := maps P J) (ModuleCat.of ℚ ℚ)).diagram ≅
      O.openModule.diagram),
    IsCanonicalComplexOrientation P J A O e θ ∧
    ∃ (S : Finset (indexSet P J)) (_hcov : GA.CoversBy A (↑S : Set (indexSet P J)))
      (hv : GA.RestrictionValid A (↑S : Set (indexSet P J)))
      (h : GA.UnitsAt A.lab ℚ),
      let AS := A.restrict (↑S : Set (indexSet P J)) hv
      let hS := VA.unitsAt_restrict A (↑S : Set (indexSet P J)) hv ℚ h
      haveI : CompactSpace ↥AS.boundary := by
        have hbe : AS.boundary = ∅ := hbd
        rw [hbe]
        infer_instance
      ∃ (I : ImplicitAtlas.Full.SA.VirtualInput AS ℚ hS O)
        (W : ImplicitAtlas.Full.SA.VirtualResolution I)
        (z_rel : ↥(ImplicitAtlas.Full.SA.relativeSteenrodH ℚ
          (W.T.lift.pushforward ℚ) (degree P)))
        (z_loc : ImplicitAtlas.Full.SA.localSteenrodH ℚ W.S.B (degree P))
        (c_comp : ((VA.virtualRel AS ℚ hS).obj (VA.fullSupport (maps P J))).homology (degree P) ≃ₗ[ℚ]
          HA.compactCechH (VA.orientationComplex O AS.boundary) (degree P)),
        I.e = VA.restrictFrames A (↑S : Set (indexSet P J)) hv ℚ O e ∧
        ImplicitAtlas.Full.SA.IsVirtualClass W z_rel ∧
        ImplicitAtlas.Full.SA.ProjectionStatement W ∧
        VA.comparisonSquare (VA.virtualRel AS ℚ hS) (VA.orientationComplex O AS.boundary)
          I.j (degree P) c_comp ∧
        (∀ x : SourceCech P J A O,
          v x = VA.evaluateCycle c_comp (VA.virtualPushClass AS ℚ hS) I.τ x) ∧
        ImplicitAtlas.Full.SA.steenrodToRelative ℚ (W.T.lift.pushforward ℚ) (degree P) z_loc =
          z_rel ∧
        let C_const := ImplicitAtlas.Full.SA.constantAdaptation ℚ (maps P J) (ModuleCat.of ℚ ℚ)
        ∃ (chg : ImplicitAtlas.Full.SA.ChangeTrivialization ℚ W.S.B C_const)
          (e_const : ImplicitAtlas.Full.SA.InverseComplex.Hom
            (ImplicitAtlas.Full.SA.localNerveSystem ℚ C_const)
            ((ImplicitAtlas.Full.SA.nerveSystem ℚ (maps P J)).reindex C_const.forget)),
          ChangeTrivializationCompatible (VA.vanishingOpen O ∅)
            (θ.hom ≫ GW.toVanishingEmpty O rfl) W.S chg ∧
          (∀ (p : ℕ) (Q : C_const.Refines)
            (T : ImplicitAtlas.Full.SA.nerveFaces Q.val (p + 1)) (r : ℚ),
            ImplicitAtlas.Full.SA.nerveCoordinates ℚ Q.val (p + 1)
              ((e_const.app Q).f (Int.negSucc p)
                (DirectSum.lof ℚ (ImplicitAtlas.Full.SA.nerveFaces Q.val (p + 1))
                  (fun T' => ↥((C_const.transport Q).fiber
                    (ImplicitAtlas.Full.SA.transportMin T'))) T r)) =
              r • Finsupp.single T (1 : ℚ)) ∧
          HomologicalComplex.homologyMap
            (chg.roof ℚ ≫ ImplicitAtlas.Full.SA.InverseComplex.alongMap _
              (OrderHom.id)
              (e_const.reindex (ImplicitAtlas.Full.SA.AdaptedPartition.toRight ℚ W.S.B C_const)))
            (-(degree P)) z_loc =
            HomologicalComplex.homologyMap
              (ImplicitAtlas.Full.SA.limitRestriction
                (ImplicitAtlas.Full.SA.nerveSystem ℚ (maps P J))
                (C_const.forget.comp
                  (ImplicitAtlas.Full.SA.AdaptedPartition.toRight ℚ W.S.B C_const)))
              (-(degree P)) z

/-! ### Pushforward equations and representation criterion (locked by `WT02` & `WT03`) -/

/-- **Definition 9.3.1**: the two pushforward equations characterizing `c ∈ H_d(M̄_{g,n} × Xⁿ; ℚ)`
simultaneously as the Čech dual pushforward of `v` and as the Steenrod pushforward of `z`
along the actual stabilization-evaluation map `stEval P J`. -/
def pushEquations (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O) (v : SourceCech P J A O →ₗ[ℚ] ℚ)
    (z : SA.SteenrodH ℚ (maps P J) (degree P)) (c : Output P) : Prop :=
  (∀ η : Output P →ₗ[ℚ] ℚ, η c = v (pullTest P J A O e (stEval P J) η)) ∧
    SA.steenrodPush ℚ (degree P) (stEval P J) z = singularImage P c

/-- `c ∈ H_d(M̄_{g,n} × Xⁿ; ℚ)` is represented by the Gromov–Witten virtual fundamental class
for `(P, J)`: there exist a boundaryless GW07 implicit atlas `A` with Prop. 9.2.6 orientation
`(O, e)`, a virtual fundamental class functional `v` (`VA.IsVFCWith`), and its SA05 Steenrod
lift `z` (`realizesLift`) satisfying both pushforward equations `pushEquations`. -/
def represented (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)] (c : Output P) : Prop :=
  ∃ (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O) (h : GA.UnitsAt A.lab ℚ)
    (v : SourceCech P J A O →ₗ[ℚ] ℚ) (z : SA.SteenrodH ℚ (maps P J) (degree P)),
    A.boundary = ∅ ∧ atlasRealization P J A O e ∧ VA.IsVFCWith A ℚ h O e v ∧
    realizesLift P J A O e v z ∧ pushEquations P J A O e v z c

/-! ### Pending statements: existence, uniqueness, and pushforward compatibility -/

/-- **Pending statements for `WT02`** (to be proved from GW, VA, SA):
1. Existence of a represented Gromov–Witten class `c : Output P` for every `(P, J)` with
   compact Hausdorff moduli space `maps P J`.
2. Uniqueness of the represented class `c` for fixed `(P, J)`.
3. Compatibility of the Čech dual pushforward and the Steenrod pushforward: every GW07
   realization `(A, O, e, h, v, z)` with `VA.IsVFCWith` and `realizesLift` satisfies both
   clauses of `pushEquations` for a unique `c : Output P`, and `singularImage P` is injective
   on `Output P` (finite CW identification). -/
def RepresentedPushStatement : Prop :=
  (∀ (P : Input) (J : Tame P.X) [CompactSpace (maps P J)] [T2Space (maps P J)],
    ∃ c : Output P, represented P J c) ∧
  (∀ (P : Input) (J : Tame P.X) [CompactSpace (maps P J)] [T2Space (maps P J)]
    (c₁ c₂ : Output P), represented P J c₁ → represented P J c₂ → c₁ = c₂) ∧
  (∀ (P : Input) (J : Tame P.X) [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O) (h : GA.UnitsAt A.lab ℚ)
    (v : SourceCech P J A O →ₗ[ℚ] ℚ) (z : SA.SteenrodH ℚ (maps P J) (degree P)),
    A.boundary = ∅ → atlasRealization P J A O e → VA.IsVFCWith A ℚ h O e v →
    realizesLift P J A O e v z →
      ∃! c : Output P, pushEquations P J A O e v z c) ∧
  (∀ (P : Input), Function.Injective (singularImage P))

end ImplicitAtlas.Full.WT
end

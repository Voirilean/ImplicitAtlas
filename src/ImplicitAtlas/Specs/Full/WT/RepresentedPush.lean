import ImplicitAtlas.Specs.Full.WT.StableInput
import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow
import ImplicitAtlas.Specs.Full.GW.GromovWitten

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
      ChartMatchesGW P J A D atlas S data τ hs h hst hb hf hA hcompact hcov ∧
      (∀ I : Finset ↥S, GW.Vertical.OpenOriented (τ I) (cOnePair P)) ∧
      (∀ (x : maps P J) (U : Opens (maps P J)) (hx : x ∈ U),
        θ.hom.app (op U) ≫ HA.openGerm O.openModule U x hx ≠ 0)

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
        ∀ (w : HA.compactCechH (GW.constRationalComplex Y) (degree P)), w = α → True)) ∧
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

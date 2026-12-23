import ImplicitAtlas.Specs.ChainRegrading
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.WT.StableInput.Homology
import ImplicitAtlas.Impl.Full.WT.StableInput.Small

/-!
# WT01: the typed input of the Gromov–Witten part of the acceptance statement

Pardon, *Implicit atlases and virtual fundamental cycles* (arXiv:1309.2370v6), §9
(pp. 94–100).  The input is a genus `g`, a number of markings `n` with `2g + n > 2`,
a closed symplectic manifold and an integral class `β`.  Almost complex structures,
moduli spaces and evaluation maps are attached to the input here; atlases, compactness,
comparison isomorphisms and the existence of Gromov–Witten classes are not part of it.
Statements still to be proved are collected as `Prop`s and are not asserted.
-/

noncomputable section
open scoped Manifold ContDiff
open CategoryTheory

namespace ImplicitAtlas.Full.WT

/-! ### The Deligne–Mumford coarse space -/

section Curves
variable {g n : ℕ}

/-- A curve chart whose normalizing surfaces map holomorphically to the total space.
The `DM.CurvePatch` data only relate the surfaces to the fibres differentiably. -/
def HolomorphicPatch (P : DM.CurvePatch g n) : Prop :=
  ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, DM.TotalModel g n) ω
    (fun z => ((P.geom.norm b).ν z).val)

/-- The coarse moduli topology on isomorphism classes of stable curves: the finest
topology for which the classifying map of every holomorphic curve chart is continuous.
No compactness, separation or coverage property is built in. -/
def dmTopology (g n : ℕ) : TopologicalSpace (DM.StableClasses g n) :=
  ⨆ P : {P : DM.CurvePatch g n // HolomorphicPatch P},
    TopologicalSpace.coinduced P.1.base P.1.topB

/-- The Deligne–Mumford coarse space, as a space in the lowest universe. -/
def DMspace (g n : ℕ) : TopCat.{0} :=
  letI : TopologicalSpace (Shrink.{0} (DM.StableClasses g n)) :=
    TopologicalSpace.coinduced (equivShrink (DM.StableClasses g n)) (dmTopology g n)
  TopCat.of (Shrink.{0} (DM.StableClasses g n))

/-- The point of the coarse space determined by a stable marked curve. -/
def dmPoint (A : DM.StableMarked g n) : DMspace g n :=
  equivShrink (DM.StableClasses g n) (DM.DMcoarsePoint _ A)

/-- Properties of the coarse space still to be proved: holomorphic curve charts cover it,
their classifying maps are open, and it is compact Hausdorff. -/
def DMSpaceStatement (g n : ℕ) : Prop :=
  (∀ x : DM.StableClasses g n, ∃ P : DM.CurvePatch g n,
      HolomorphicPatch P ∧ x ∈ Set.range P.base) ∧
  (∀ P : DM.CurvePatch g n, HolomorphicPatch P →
      @IsOpenMap _ _ P.topB (dmTopology g n) P.base) ∧
  CompactSpace (DMspace g n) ∧ T2Space (DMspace g n)

end Curves

/-! ### Closed symplectic targets -/

/-- A smooth closed two-form on a boundaryless finite-dimensional smooth manifold.
`form x` is written in the chart frame at `x`; smoothness and closedness are tested after
pulling the neighbouring values back to one extended chart with its derivative. -/
structure smoothClosedForm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    (form : X → (E →ₗ[ℝ] E →ₗ[ℝ] ℝ)) : Prop where
  manifold : IsManifold 𝓘(ℝ, E) ∞ X
  finite : FiniteDimensional ℝ E
  alternating : ∀ x v, form x v v = 0
  smooth : ∀ x v w, ContDiffOn ℝ ∞
    (fun y => AN.chartTwoForm 𝓘(ℝ, E) X form x y v w) (extChartAt 𝓘(ℝ, E) x).target
  closed : ∀ x, ∀ y ∈ (extChartAt 𝓘(ℝ, E) x).target, ∀ u v w,
    AN.extDeriv (extChartAt 𝓘(ℝ, E) x).target
      (AN.chartTwoForm 𝓘(ℝ, E) X form x) y u v w = 0

/-- A closed symplectic manifold of real dimension `dim`.  The model is the whole of
`ℝ^dim`, so there is no boundary. -/
structure ClosedTarget where
  dim : ℕ
  space : TopCat.{0}
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin dim)) space]
  compact : CompactSpace space
  hausdorff : T2Space space
  omega : space → (EuclideanSpace ℝ (Fin dim) →ₗ[ℝ] EuclideanSpace ℝ (Fin dim) →ₗ[ℝ] ℝ)
  symplectic : ∀ x, GW.symplecticFiber (omega x)
  smoothClosed : smoothClosedForm space omega

attribute [instance] ClosedTarget.charted

/-- A field of endomorphisms, written in the chart frames, is smooth: its action on each
vector of a local frame, pulled back to that frame, is smooth. -/
def smoothField (X : ClosedTarget)
    (J : X.space → (EuclideanSpace ℝ (Fin X.dim) →ₗ[ℝ] EuclideanSpace ℝ (Fin X.dim))) : Prop :=
  letI := X.smoothClosed.manifold
  ∀ (x : X.space) (v : EuclideanSpace ℝ (Fin X.dim)),
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) ∞
      (fun y =>
        (trivializationAt (EuclideanSpace ℝ (Fin X.dim))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim))) x).continuousLinearMapAt ℝ y
          (J y ((trivializationAt (EuclideanSpace ℝ (Fin X.dim))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim))) x).symmL ℝ y v)))
      (chartAt (EuclideanSpace ℝ (Fin X.dim)) x).source

/-- Smooth `ω`-tame almost complex structures (§9.1). -/
def Tame (X : ClosedTarget) : Type :=
  {J : X.space → (EuclideanSpace ℝ (Fin X.dim) →ₗ[ℝ] EuclideanSpace ℝ (Fin X.dim)) //
    smoothField X J ∧ ∀ x, GW.tameFiber (X.omega x) (J x)}

/-- The closed target in the form used by the Gromov–Witten files. -/
def ClosedTarget.toClosed (X : ClosedTarget) :
    GW.ClosedSymplectic (EuclideanSpace ℝ (Fin X.dim)) X.space where
  compact := X.compact
  hausdorff := X.hausdorff
  symp :=
    { manifold := X.smoothClosed.manifold
      finite := X.smoothClosed.finite
      omega := fun x => X.omega x
      skew := fun x v w => by
        have h := (X.symplectic x).1
        have h2 := h (v + w)
        simp only [map_add, LinearMap.add_apply, h v, h w, zero_add, add_zero] at h2
        change X.omega x v w = -X.omega x w v
        linarith
      nondegenerate := fun x v hv => (X.symplectic x).2 v hv
      smooth := X.smoothClosed.smooth
      closed := X.smoothClosed.closed }

theorem smoothField_tangent (X : ClosedTarget)
    (J : X.space → (EuclideanSpace ℝ (Fin X.dim) →ₗ[ℝ] EuclideanSpace ℝ (Fin X.dim)))
    (hJ : smoothField X J) :
    letI := X.smoothClosed.manifold
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)).tangent
      𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) X.space =>
        (⟨v.1, J v.1 v.2⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) X.space)) := by
  letI := X.smoothClosed.manifold
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)))).contMDiffAt, ?_⟩
  set e := trivializationAt (EuclideanSpace ℝ (Fin X.dim))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim))) p.1 with he
  have hid := (Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)))
    (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)).tangent) (n := ∞)
    (f := fun q : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) X.space => q)
    (x₀ := p)).mp contMDiffAt_id
  obtain ⟨hproj, hfib⟩ := hid
  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin X.dim))
  have hbase : p.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.1
  have hsum : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)).tangent
      𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) ∞
      (fun q : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) X.space =>
        ∑ i, (b.coord i).toContinuousLinearMap ((e q).2) •
          e.continuousLinearMapAt ℝ q.1 (J q.1 (e.symmL ℝ q.1 (b i)))) p := by
    refine ContMDiffAt.sum fun i _ => ?_
    refine ContMDiffAt.smul ?_ ?_
    · exact ((b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt).comp p hfib
    · have h := (hJ p.1 (b i)).contMDiffAt
        ((chartAt (EuclideanSpace ℝ (Fin X.dim)) p.1).open_source.mem_nhds
          (mem_chart_source _ p.1))
      exact h.comp p hproj
  refine hsum.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) X.space in nhds p,
      q.1 ∈ e.baseSet :=
    (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hbase)
  filter_upwards [hev] with q hq
  have hw : (e q).2 = e.continuousLinearMapAt ℝ q.1 q.2 := by
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hq]
  have hv : e.symmL ℝ q.1 ((e q).2) = q.2 := by
    rw [hw, Trivialization.symmL_continuousLinearMapAt _ hq]
  have hr : (e ⟨q.1, J q.1 q.2⟩).2 = e.continuousLinearMapAt ℝ q.1 (J q.1 q.2) := by
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hq]
  change (e ⟨q.1, J q.1 q.2⟩).2 = _
  rw [hr]
  have hdec : (q.2 : EuclideanSpace ℝ (Fin X.dim)) =
      ∑ i, (b.coord i) ((e q).2) • e.symmL ℝ q.1 (b i) := by
    conv_lhs => rw [← hv, ← b.sum_repr ((e q).2)]
    simp only [map_sum, map_smul, Basis.coord_apply]
  conv_lhs => rw [hdec]
  simp only [map_sum, map_smul]
  rfl

/-- A tame almost complex structure in the form used by the Gromov–Witten files. -/
def Tame.toTameJ {X : ClosedTarget} (J : Tame X) : GW.TameJ X.toClosed :=
  letI := X.smoothClosed.manifold
  letI := X.smoothClosed.finite
  let endo : ∀ x : X.space,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) x :=
    fun x => (LinearMap.toContinuousLinearMap (J.val x) :
      EuclideanSpace ℝ (Fin X.dim) →L[ℝ] EuclideanSpace ℝ (Fin X.dim))
  have hsq : ∀ x v, endo x (endo x v) = -v := fun x v => (J.property.2 x).1 v
  have htan : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)).tangent
      𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) X.space =>
        (⟨v.1, endo v.1 v.2⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim)) X.space)) :=
    smoothField_tangent X J.val J.property.1
  { ac :=
      { manifold := X.smoothClosed.manifold
        finite := X.smoothClosed.finite
        endo := endo
        sq := hsq
        smooth := fun _ hY => htan.comp hY }
    smooth := htan
    tame := fun x v hv => (J.property.2 x).2 v hv }

/-! ### The input and the output -/

/-- The input of the Gromov–Witten statement (§9). -/
structure Input where
  g : ℕ
  n : ℕ
  stable : 2 * g + n > 2
  X : ClosedTarget
  beta : ((HA.singularFunctor ℤ).obj X.space).homology 2

/-- `β` in the singular homology model used by the moduli problem. -/
def Input.homologyClass (P : Input) : GW.H₂ P.X.space := toSingHom P.X.space P.beta

open Classical in
/-- The pairing `⟨c₁(X), β⟩`.  It is characterised by `GW.FirstChernNumber`, for some tame
structure; `GW.FirstChernStatement` is the assertion that it exists and does not depend on
the choice.  The value is zero if no such number exists. -/
def cOnePair (P : Input) : ℤ :=
  if h : ∃ m : ℤ, ∃ J : Tame P.X, GW.FirstChernNumber J.toTameJ P.homologyClass m then
    h.choose else 0

/-- The degree (9.2.4) of the Gromov–Witten class. -/
def degree (P : Input) : ℤ := GW.gwDegree P.g P.n P.X.dim (cOnePair P)

/-- The group `H_d(M̄_{g,n} × Xⁿ; ℚ)` in which the class of Definition 9.3.1 lives,
`d = degree P`; it vanishes when `d < 0`. -/
def Output (P : Input) : ModuleCat.{0} ℚ :=
  ((chainRegrade 0).obj ((HA.singularFunctor ℚ).obj
    (TopCat.of (↥(DMspace P.g P.n) × (Fin P.n → P.X.space))))).homology (-(degree P))

/-! ### The moduli space of stable maps -/

/-- The actual moduli space `M̄^β_{g,n}(X)` with the Gromov topology determined by a given
family of graph metrics `D` and basis laws `h` (Def. 9.1.3). -/
def mapsWith (P : Input) (J : Tame P.X) (D : GW.GraphMetrics P.X.space)
    (h : DM.BasisLaws (GW.gromovBasis (J := J.toTameJ) (β := P.homologyClass)
      (g := P.g) (n := P.n) D)) : TopCat :=
  @TopCat.of (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)
    (GW.gromovTopology D J.toTameJ P.homologyClass P.g P.n h)

/-- The evaluation map `[C, u] ↦ ([st C], (u(lᵢ))ᵢ)` exists on classes and is continuous:
stabilisation of the domain descends, and on representatives the map is `GW.tautological`. -/
def TautologicalStatement (P : Input) (J : Tame P.X) (D : GW.GraphMetrics P.X.space)
    (h : DM.BasisLaws (GW.gromovBasis (J := J.toTameJ) (β := P.homologyClass)
      (g := P.g) (n := P.n) D)) : Prop :=
  GW.TautologicalMapStatement J.toTameJ P.homologyClass P.g P.n
    (GW.gromovTopology D J.toTameJ P.homologyClass P.g P.n h) (DMspace P.g P.n) dmPoint

/-- `GW.StableMapSpace` is `Small.{0}`: every stable map's domain is isomorphic to some
`c.curve` (`c : CurveCode P.g P.n : Type`), and transporting `u` yields a code in `Type`
that uniquely determines the isomorphism class. -/
instance small_stableMapSpace (P : Input) (J : Tame P.X) :
    Small.{0} (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n) := by
  classical
  let Code : Type := Σ c : CurveCode P.g P.n, c.T → P.X.space
  let encode : GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n → Code := fun x =>
    let a := Quotient.out x
    let hc := exists_code a.domain
    let e := hc.choose_spec.some
    ⟨hc.choose, fun y => a.u (e.hom.symm y)⟩
  have h_iso : ∀ {a b : GW.StableMap J.toTameJ P.homologyClass P.g P.n}
      {ca cb : CurveCode P.g P.n} (ea : GW.MarkedCurve.Iso a.domain ca.curve)
      (eb : GW.MarkedCurve.Iso b.domain cb.curve),
      (⟨ca, fun z => a.u (ea.hom.symm z)⟩ : Code) = ⟨cb, fun z => b.u (eb.hom.symm z)⟩ →
      a.Isomorphic b := by
    intro a b ca cb ea eb h
    rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hu⟩
    have hu' : (fun z => a.u (ea.hom.symm z)) = (fun z => b.u (eb.hom.symm z)) := eq_of_heq hu
    refine ⟨ea.trans eb.symm, fun z => ?_⟩
    have hz := congrFun hu' (ea.hom z)
    change a.u z = b.u (eb.hom.symm (ea.hom z))
    rw [← hz, Equiv.symm_apply_apply]
  refine small_of_injective (f := encode) fun x y hxy => ?_
  have h1 : (Quotient.out x).Isomorphic (Quotient.out y) := h_iso _ _ hxy
  calc x = Quotient.mk _ (Quotient.out x) := (Quotient.out_eq x).symm
    _ = Quotient.mk _ (Quotient.out y) := Quotient.sound h1
    _ = y := Quotient.out_eq y

open Classical in
/-- The moduli space `M̄^β_{g,n}(X)` with its Gromov topology (Def. 9.1.3), as a space in
`TopCat.{0}` via `Shrink.{0}` (matching `DMspace` and the targets `WT02` and `WT03`).  It
picks a graph-metrics family satisfying the basis laws, Gromov tests and tautological-map
statement when one exists (asserted by `StableInputStatement`), and the indiscrete topology
`⊤` otherwise. -/
def maps (P : Input) (J : Tame P.X) : TopCat.{0} :=
  letI : TopologicalSpace (Shrink.{0} (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n)) :=
    if hex : ∃ (D : GW.GraphMetrics P.X.space)
        (h : DM.BasisLaws (GW.gromovBasis (J := J.toTameJ) (β := P.homologyClass)
          (g := P.g) (n := P.n) D)),
        GW.GromovTests D J.toTameJ P.homologyClass P.g P.n ∧ TautologicalStatement P J D h then
      TopologicalSpace.coinduced
        (equivShrink (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n))
        (GW.gromovTopology hex.choose J.toTameJ P.homologyClass P.g P.n hex.choose_spec.choose)
    else
      ⊤
  TopCat.of (Shrink.{0} (GW.StableMapSpace J.toTameJ P.homologyClass P.g P.n))

/-- The statements about the input still to be proved. -/
def StableInputStatement (P : Input) : Prop :=
  DMSpaceStatement P.g P.n ∧ Nonempty (Tame P.X) ∧ GW.FirstChernStatement P.X.toClosed ∧
  ∀ J : Tame P.X, ∃ D : GW.GraphMetrics P.X.space,
    ∃ h : DM.BasisLaws (GW.gromovBasis (J := J.toTameJ) (β := P.homologyClass)
      (g := P.g) (n := P.n) D),
      GW.GromovTests D J.toTameJ P.homologyClass P.g P.n ∧ TautologicalStatement P J D h

end ImplicitAtlas.Full.WT

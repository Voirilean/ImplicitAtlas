import ImplicitAtlas.Specs.Full.AN.Floer.FloerMarkedSubcurve
import ImplicitAtlas.Specs.Full.AN.Floer.FloerUniversalCurve

/-! Pardon, Defs. 10.3.2(v), 10.6.1 and C.1.4. A candidate identification
with one marked fibre and a local family of such candidates. The analytic
dependence of the family and the uniqueness of its germ are separate questions. -/
noncomputable section
open scoped Manifold ContDiff Classical Topology
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
  {u : FloerSmoothBuilding σ T p γminus γplus} {Dm : FloerMorseDeformation σ.Orbit p u.orbit st}
  {ι : Type} [Fintype ι]
  {S : FloerSlices u Dm ι} {D : FloerCylinderDeformation T p}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {IX : ModelWithCorners ℝ EX HX} {IY : ModelWithCorners ℝ EY HY}
  [ChartedSpace HX X] [ChartedSpace HY Y]

namespace FloerFibreMap
variable (C : FloerMarkedSubcurve S D) (β : ι)
  (U : FloerUniversalCurve (S.obstructionRanks β) X Y IX IY)
  (z : S.LambdaCoordinates D) (hz : z ∈ C.domain)

/-- Retained representatives on the original block, including both sides of internal nodes. -/
def retained : Set T.Preimage :=
  {q | D.Kept (C.alpha z hz) q ∧ q ∈ Dm.fit.subcurve T (S.block β)}

def glue (q : retained C β z hz) : C.subcurve z hz β :=
  ⟨Quotient.mk (D.sourceSetoid (C.alpha z hz)) ⟨q.val, q.property.1⟩,
   C.mem_subcurve_of_mem z hz β q.val q.property.1 q.property.2⟩

def descend (q : retained C β z hz) : C.stabilized z hz β :=
  C.quot z hz β (glue C β z hz q)

/-- The elementary pairs generating the stabilization relation. -/
def collapse (a b : C.subcurve z hz β) : Prop :=
  ∃ c, C.contracts z hz β c ∧ a.val ∈ C.onBranch z hz c ∧ b.val ∈ C.onBranch z hz c

/-- Keep only the components of the normalization surviving stabilization. -/
def surviving : Set T.Preimage :=
  {q | q ∈ retained C β z hz ∧ ¬ C.contracts z hz β q.1}

def rep (q : surviving C β z hz) : retained C β z hz := ⟨q.val, q.property.1⟩

/-- Normalization identifies overlapping parametrizations of a nonzero neck.
A zero-parameter node joins distinct branches of the tree and stays separated. -/
def sameSheet (a b : surviving C β z hz) : Prop :=
  glue C β z hz (rep C β z hz a) = glue C β z hz (rep C β z hz b) ∧
    C.branchRel z hz a.val.1 b.val.1

/-- Real differentiable isomorphism for the *varying* structure, in both directions.
The fixed atlas on the source sphere is used only over the reals. -/
def holomorphicChart (N : NormalizingSurface) (c : T.Branch)
    (f : PartialHomeomorph RiemannSphere N.carrier) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
  (∀ x ∈ f.source, ∀ v : ℂ,
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (D.complexFamily z.2.2.1 c x v) =
      N.j (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v)) ∧
  (∀ w ∈ f.target, ∀ v : TangentSpace 𝓘(ℝ, ℂ) w,
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm w (N.j w v) =
      D.complexFamily z.2.2.1 c (f.symm w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm w v))

/-- Lift of the fibre identification. At cut circles use local extensions
agreeing with the map on the retained part. Each normalized point must also
have a representative interior to a retained chart. -/
structure Lift (b : X) (e : C.stabilized z hz β ≃ U.family.family.fibre b) where
  lift : surviving C β z hz → (U.geometry.norm b).surface.carrier
  commutes : ∀ a, (U.geometry.norm b).ν (lift a) =
    e (descend C β z hz (rep C β z hz a))
  sheets : ∀ a a', lift a = lift a' ↔ sameSheet C β z hz a a'
  cover : ∀ w, ∃ a, lift a = w ∧
    {x | (a.val.1, x) ∈ surviving C β z hz} ∈ 𝓝 a.val.2
  charts : ∀ a : surviving C β z hz,
    ∃ f : PartialHomeomorph RiemannSphere (U.geometry.norm b).surface.carrier,
      a.val.2 ∈ f.source ∧ holomorphicChart (D := D) z (U.geometry.norm b).surface a.val.1 f ∧
      ∀ x ∈ f.source, ∀ h : (a.val.1, x) ∈ surviving C β z hz,
        f x = lift ⟨(a.val.1, x), h⟩

/-- A single marked isomorphism. The quotient-map test gives the homeomorphism
for the final topology of the stabilized curve, without choosing an arbitrary
topology on the abstract carrier supplied by the contraction. -/
structure At where
  base : X
  iso : C.stabilized z hz β ≃ U.family.family.fibre base
  quotient : Topology.IsQuotientMap (fun q => iso (descend C β z hz q))
  exact_collapse : ∀ a b, C.quot z hz β a = C.quot z hz β b ↔
    Relation.EqvGen (collapse C β z hz) a b
  minus : (iso (C.quot z hz β ⟨C.endMark z hz β 0, C.endMark_mem z hz β 0⟩)).val =
    U.family.end0 base
  plus : (iso (C.quot z hz β ⟨C.endMark z hz β 1, C.endMark_mem z hz β 1⟩)).val =
    U.family.end1 base
  marked : ∀ i, (iso (C.quot z hz β ⟨C.mark z hz β i, C.mark_mem z hz β i⟩)).val =
    U.family.extra i base
  normalized : Nonempty (Lift C β U z hz base iso)

variable {C β U z hz}

/-- Pairing of distinct normalization points is exactly equality after
stabilization of different source sheets, including chains of collapsed spheres. -/
theorem Lift.node_iff {b : X} {e : C.stabilized z hz β ≃ U.family.family.fibre b}
    (L : Lift C β U z hz b e) (q r : surviving C β z hz) :
    ((U.geometry.norm b).ν (L.lift q) = (U.geometry.norm b).ν (L.lift r) ∧
      L.lift q ≠ L.lift r) ↔
    (descend C β z hz (rep C β z hz q) = descend C β z hz (rep C β z hz r) ∧
      ¬ sameSheet C β z hz q r) := by
  rw [L.commutes, L.commutes, e.injective.eq_iff, ne_eq, L.sheets]

/-- Restriction of the marked isomorphism to the original subcurve when
there is no contraction, as in Proposition 10.3.3. -/
def At.unstabilized (A : At C β U z hz) (h : ∀ c, ¬ C.contracts z hz β c) :
    C.subcurve z hz β ≃ U.family.family.fibre A.base :=
  Equiv.ofBijective (fun a => A.iso (C.quot z hz β a)) (by
    constructor
    · intro x y hxy
      have hr := (A.exact_collapse x y).mp (A.iso.injective hxy)
      clear hxy
      induction hr with
      | rel _ _ hrel => obtain ⟨c, hc, _⟩ := hrel; exact (h c hc).elim
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    · intro a
      obtain ⟨q, hq⟩ := A.quotient.surjective a
      exact ⟨glue C β z hz q, hq⟩)

end FloerFibreMap

/-- Local family with specified central identification. All parameters are
relative to the prescribed stratum. Each moving mark stays in the fixed
real chart at its reference point. No regularity in parameters is assumed. -/
structure FloerFibreMap (C : FloerMarkedSubcurve S D) (β : ι)
    (U : FloerUniversalCurve (S.obstructionRanks β) X Y IX IY) where
  central : FloerFibreMap.At C β U (S.lambdaOrigin D) C.origin_mem
  domain : Set (S.LambdaCoordinates D)
  near : domain ∈ 𝓝[S.lambdaDomain D] (S.lambdaOrigin D)
  origin : S.lambdaOrigin D ∈ domain
  subset : domain ⊆ C.domain
  in_chart : ∀ z ∈ domain, ∀ i,
    z.2.2.2 i ∈ (chartAt ℂ ((S.lambdaOrigin D).2.2.2 i)).source
  atParam : ∀ z (h : z ∈ domain), FloerFibreMap.At C β U z (subset h)
  agree : atParam (S.lambdaOrigin D) origin = central

namespace FloerFibreMap
variable {C : FloerMarkedSubcurve S D} {β : ι}
  {U : FloerUniversalCurve (S.obstructionRanks β) X Y IX IY}
  (F : FloerFibreMap C β U) (z : S.LambdaCoordinates D) (h : z ∈ F.domain)

abbrev baseMap : X := (F.atParam z h).base
abbrev fibreMap : C.stabilized z (F.subset h) β ≃ U.family.family.fibre (F.baseMap z h) :=
  (F.atParam z h).iso

/-- Actual partial composition C₀ → Cα → (Cα)β → ((Cα)β)st → Y. -/
def composite (q : retained C β z (F.subset h)) : Y :=
  (F.fibreMap z h (descend C β z (F.subset h) q)).val

theorem composite_proj (q : retained C β z (F.subset h)) :
    U.family.proj (F.composite z h q) = F.baseMap z h :=
  (F.fibreMap z h (descend C β z (F.subset h) q)).property

theorem composite_origin (q : retained C β (S.lambdaOrigin D) C.origin_mem) :
    F.composite (S.lambdaOrigin D) F.origin q =
      (F.central.iso (descend C β (S.lambdaOrigin D) C.origin_mem q)).val := by
  exact congrArg (fun A : At C β U (S.lambdaOrigin D) C.origin_mem =>
    (A.iso (descend C β (S.lambdaOrigin D) C.origin_mem q)).val) F.agree

theorem composite_mark (i : Fin (S.obstructionRanks β))
    (hq : S.movingMark D z β i ∈ retained C β z (F.subset h)) :
    F.composite z h ⟨S.movingMark D z β i, hq⟩ =
      U.family.extra i (F.baseMap z h) := by
  have e : glue C β z (F.subset h) ⟨S.movingMark D z β i, hq⟩ =
      ⟨C.mark z (F.subset h) β i, C.mark_mem z (F.subset h) β i⟩ :=
    Subtype.ext (C.mark_eq' z (F.subset h) β i hq.1).symm
  unfold composite descend
  rw [e]
  exact (F.atParam z h).marked i

theorem composite_contracted (c : T.Branch) (hc : C.contracts z (F.subset h) β c)
    (q r : retained C β z (F.subset h)) (hq : q.val.1 = c) (hr : r.val.1 = c) :
    F.composite z h q = F.composite z h r := by
  have e : descend C β z (F.subset h) q = descend C β z (F.subset h) r :=
    C.quot_constant z (F.subset h) β c hc _ _
      ⟨q.val, q.property.1, hq, rfl⟩ ⟨r.val, r.property.1, hr, rfl⟩
  unfold composite
  rw [e]

/-- A total representative used only for germs interior to the retained set.
The fallback lies in the same fibre and never enters the partial map. -/
def spatial (c : T.Branch) (x : RiemannSphere) : Y :=
  if hx : (c, x) ∈ retained C β z (F.subset h) then F.composite z h ⟨(c, x), hx⟩
  else U.family.end0 (F.baseMap z h)

theorem spatial_eq (c : T.Branch) (x : RiemannSphere)
    (hx : (c, x) ∈ retained C β z (F.subset h)) :
    F.spatial z h c x = F.composite z h ⟨(c, x), hx⟩ := dif_pos hx

theorem spatial_proj (c : T.Branch) (x : RiemannSphere) :
    U.family.proj (F.spatial z h c x) = F.baseMap z h := by
  unfold spatial
  split
  · exact F.composite_proj z h _
  · exact U.family.proj_end0 _

theorem contracted_germ (c : T.Branch) (hc : C.contracts z (F.subset h) β c)
    (x : RiemannSphere) (hx : {w | (c, w) ∈ retained C β z (F.subset h)} ∈ 𝓝 x) :
    F.spatial z h c =ᶠ[𝓝 x] fun _ => F.spatial z h c x := by
  have hx' := mem_of_mem_nhds hx
  filter_upwards [hx] with y hy
  rw [F.spatial_eq z h c y hy, F.spatial_eq z h c x hx']
  exact F.composite_contracted z h c hc _ _ rfl rfl

theorem contracted_derivative_zero (c : T.Branch) (hc : C.contracts z (F.subset h) β c)
    (x : RiemannSphere) (hx : {w | (c, w) ∈ retained C β z (F.subset h)} ∈ 𝓝 x) :
    mfderiv 𝓘(ℝ, ℂ) IY (F.spatial z h c) x = 0 := by
  rw [(F.contracted_germ z h c hc x hx).mfderiv_eq, mfderiv_const]

/-- Interior spatial differentiability follows from the marked identification,
independently of any smooth dependence on the parameters. -/
theorem spatial_differentiable (c : T.Branch) (x : RiemannSphere)
    (hx : {w | (c, w) ∈ retained C β z (F.subset h)} ∈ 𝓝 x) :
    MDifferentiableAt 𝓘(ℝ, ℂ) IY (F.spatial z h c) x := by
  by_cases hc : C.contracts z (F.subset h) β c
  · exact mdifferentiableAt_const.congr_of_eventuallyEq (F.contracted_germ z h c hc x hx)
  obtain ⟨L⟩ := (F.atParam z h).normalized
  have hx' := mem_of_mem_nhds hx
  let a : surviving C β z (F.subset h) := ⟨(c, x), hx', hc⟩
  obtain ⟨f, hfx, hf, agrees⟩ := L.charts a
  have hn : f.source ∈ 𝓝 x := f.open_source.mem_nhds hfx
  have hdf := (hf.1.contMDiffAt hn).mdifferentiableAt (by simp)
  have hdν := (U.geometry.norm (F.baseMap z h)).smooth.mdifferentiable (by simp) (f x)
  apply (hdν.comp x hdf).congr_of_eventuallyEq
  filter_upwards [hx, hn] with w hw hwf
  have hw' : (c, w) ∈ surviving C β z (F.subset h) := ⟨hw, hc⟩
  rw [F.spatial_eq z h c w hw, Function.comp_apply, agrees w hwf hw']
  exact (congrArg Subtype.val (L.commutes ⟨(c, w), hw'⟩)).symm

theorem spatial_vertical (c : T.Branch) (x : RiemannSphere)
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) IY (F.spatial z h c) x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mfderiv 𝓘(ℝ, ℂ) IY (F.spatial z h c) x v ∈
      U.family.family.vertical IX IY (F.spatial z h c x) := by
  have ep : U.family.family.proj ∘ F.spatial z h c = fun _ => F.baseMap z h :=
    funext (F.spatial_proj z h c)
  have ez : mfderiv 𝓘(ℝ, ℂ) IX (U.family.family.proj ∘ F.spatial z h c) x = 0 := by
    rw [ep, mfderiv_const]
  rw [mfderiv_comp x (U.geometry.projection.mdifferentiableAt (by simp)) hd] at ez
  exact DFunLike.congr_fun ez v

/-- The actual real spatial differential in the smooth vertical space. -/
def verticalDerivative (c : T.Branch) (x : RiemannSphere)
    (hx : {w | (c, w) ∈ retained C β z (F.subset h)} ∈ 𝓝 x)
    (_hs : F.spatial z h c x ∈ U.family.family.smoothLocus IX IY)
    : TangentSpace 𝓘(ℝ, ℂ) x →ₗ[ℝ] U.family.family.vertical IX IY (F.spatial z h c x) :=
  (mfderiv 𝓘(ℝ, ℂ) IY (F.spatial z h c) x).toLinearMap.codRestrict _
    (F.spatial_vertical z h c x (F.spatial_differentiable z h c x hx))

/-- All variables preceding M in (C.1.6), except the final spatial
variable. The moving marks use the reindexing in LambdaCoordinates. -/
abbrev Coordinates (S : FloerSlices u Dm ι) (D : FloerCylinderDeformation T p) :=
  (Fin T.nBubble → ℂ) × (Fin (k - 1) → ℝ) × (Fin D.dim → ℝ) × (Fin S.markCount → ℂ)

def coords (S : FloerSlices u Dm ι) (D : FloerCylinderDeformation T p)
    (a : S.LambdaCoordinates D) : Coordinates S D :=
  (a.1, a.2.1, a.2.2.1, fun i => chartAt ℂ ((S.lambdaOrigin D).2.2.2 i) (a.2.2.2 i))

theorem coords_injective : Set.InjOn (coords S D) F.domain := by
  intro a ha b hb he
  obtain ⟨e₁, e₂, e₃, e₄⟩ := (show a.1 = b.1 ∧ a.2.1 = b.2.1 ∧
      a.2.2.1 = b.2.2.1 ∧ (coords S D a).2.2.2 = (coords S D b).2.2.2 from
      ⟨congrArg (fun t : Coordinates S D => t.1) he, congrArg (fun t : Coordinates S D => t.2.1) he,
        congrArg (fun t : Coordinates S D => t.2.2.1) he, congrArg (fun t : Coordinates S D => t.2.2.2) he⟩)
  refine Prod.ext e₁ (Prod.ext e₂ (Prod.ext e₃ (funext fun i => ?_)))
  exact (chartAt ℂ ((S.lambdaOrigin D).2.2.2 i)).injOn
    (F.in_chart a ha i) (F.in_chart b hb i) (congrFun e₄ i)

/-- The entire partial domain, before imposing any smoothness conditions. -/
def rawDomain (c : T.Branch) : Set (S.LambdaCoordinates D × RiemannSphere) :=
  {t | ∃ ht : t.1 ∈ F.domain, (c, t.2) ∈ retained C β t.1 (F.subset ht)}

/-- Closeness to the specified central map expressed on retained
representatives. This also tests convergence when the spatial variable moves.
Only the germ of the representative on the partial domain matters. -/
def NearCentral : Prop :=
  (∃ b : S.LambdaCoordinates D → X, (∀ a ha, b a = F.baseMap a ha) ∧
    ContinuousWithinAt b F.domain (S.lambdaOrigin D)) ∧
  ∀ c : T.Branch, ∃ f : S.LambdaCoordinates D × RiemannSphere → Y,
    (∀ a ha x (hx : (c, x) ∈ retained C β a (F.subset ha)),
      f (a, x) = F.composite a ha ⟨(c, x), hx⟩) ∧
    ∀ x, (S.lambdaOrigin D, x) ∈ F.rawDomain c →
      ContinuousWithinAt f (F.rawDomain c) (S.lambdaOrigin D, x)

/-- Work locally inside the retained region relative to the stratum.
Exclude the punctures of C₀ and the nodes of the target fibre. No regularity
of the artificial extension across a moving cut is required. -/
def smoothDomain (c : T.Branch) : Set (S.LambdaCoordinates D × RiemannSphere) :=
  {t | T.IsSmoothPoint (c, t.2) ∧
    F.rawDomain c ∈ 𝓝[(S.lambdaDomain D) ×ˢ Set.univ] t ∧
    ∃ ht : t.1 ∈ F.domain, (c, t.2) ∈ retained C β t.1 (F.subset ht) ∧
      F.spatial t.1 ht c t.2 ∈ U.family.family.smoothLocus IX IY}

/-- Joint real smoothness on the local smooth domain of C.1.4, including
the spatial variable. The test uses the ambient real parameter space and
relative derivatives on the admissible faces. -/
def JointlySmooth : Prop :=
  (∃ b : Coordinates S D → X, (∀ a ha, b (coords S D a) = F.baseMap a ha) ∧
    ContMDiffOn 𝓘(ℝ, Coordinates S D) IX ∞ b (coords S D '' F.domain)) ∧
  ∀ c : T.Branch, ∃ f : Coordinates S D × RiemannSphere → Y,
    (∀ a ha x (hx : (c, x) ∈ retained C β a (F.subset ha)),
      f (coords S D a, x) = F.composite a ha ⟨(c, x), hx⟩) ∧
    ContMDiffOn ((𝓘(ℝ, Coordinates S D)).prod 𝓘(ℝ, ℂ)) IY ∞ f
      (Prod.map (coords S D) id '' F.smoothDomain c)

/-- Local existence for a given central identification, without smooth
dependence as a premise. -/
def ExistsNear (A : At C β U (S.lambdaOrigin D) C.origin_mem) : Prop :=
  ∃ G : FloerFibreMap C β U, G.central = A ∧ G.NearCentral

/-- Local uniqueness concerns germs, not choices of domains or charts. -/
def UniqueNear (A : At C β U (S.lambdaOrigin D) C.origin_mem) : Prop :=
  ∀ G H : FloerFibreMap C β U, G.central = A → H.central = A → G.NearCentral → H.NearCentral →
    ∀ᶠ a in 𝓝[S.lambdaDomain D] (S.lambdaOrigin D),
      ∃ (hg : a ∈ G.domain) (hh : a ∈ H.domain), G.atParam a hg = H.atParam a hh

/-- Smooth dependence is a separate assertion after possible shrinking. -/
def SmoothDependence (A : At C β U (S.lambdaOrigin D) C.origin_mem) : Prop :=
  ∀ G : FloerFibreMap C β U, G.central = A → G.NearCentral →
    ∃ H : FloerFibreMap C β U, H.domain ⊆ G.domain ∧
      (∀ a ha hg, H.atParam a ha = G.atParam a hg) ∧ H.JointlySmooth

end FloerFibreMap
end ImplicitAtlas.Full.AN
end

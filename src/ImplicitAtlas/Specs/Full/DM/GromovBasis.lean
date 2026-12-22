import ImplicitAtlas.Impl.Full.DM.GromovBasis.Basic

/-!
# DM05: curve families and neighborhood tests

Pardon §§9.1–2, B.1, C.1. The bundle below concerns the curves themselves.
GW03 and HF03 supply their respective moduli, equations and fixed discrete data.
-/
noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.DM
open GW

variable {g n r ℓ : ℕ}

abbrev PointedClasses (g n : ℕ) := Quotient (UniversalCurve.setoid (markedRelation g n))

/-- The full base dimension is needed even though the normalization uses
one-dimensional complex charts. In particular the three-pointed sphere
has a zero-dimensional base. -/
abbrev BaseModel (g n : ℕ) := Fin (3*g + n - 3) → ℂ
abbrev TotalModel (g n : ℕ) := Fin (3*g + n - 3 + 1) → ℂ

/-- Dimension-variable version of the DM01–02 chart. We store a genuine
nodal family in the sense of (B.1.3). The group acts on its actual total
space. The quotient will only be taken in the maps to coarse classes. -/
structure CurvePatch (g n : ℕ) where
  B : Type
  [topB : TopologicalSpace B]
  [chartsB : ChartedSpace (BaseModel g n) B]
  [analyticB : IsManifold 𝓘(ℂ, BaseModel g n) ω B]
  T : Type
  [topT : TopologicalSpace T]
  [chartsT : ChartedSpace (TotalModel g n) T]
  [analyticT : IsManifold 𝓘(ℂ, TotalModel g n) ω T]
  F : AN.NodalCurveFamily B T n
  geom : AN.NodalGeometry F 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
  hol : ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω F.proj
  proper : ∀ K : Set B, IsCompact K → IsCompact (F.proj ⁻¹' K)
  sections : ∀ i, ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω (F.mark i)
  obj : B → StableMarked g n
  realise : ∀ b, (obj b).val.curve.C ≃ₜ ↥(F.fibre b)
  mark : ∀ b i, (realise b ((obj b).val.mark i)).val = F.mark i b
  norm : ∀ b, (obj b).val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (geom.norm b).surface.carrier
  descent : ∀ b z, realise b ((obj b).val.curve.ν z) = (geom.norm b).ν (norm b z)
  G : Type
  [grp : Group G]
  [fin : Finite G]
  [baseAction : MulAction G B]
  [totalAction : MulAction G T]
  actB : ∀ γ : G, ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (fun b : B => γ • b)
  actT : ∀ γ : G, ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (fun z : T => γ • z)
  equivariant : ∀ (γ : G) z, F.proj (γ • z) = γ • F.proj z
  lift : ∀ (γ : G) b, MarkedCurve.Iso (obj b).val (obj (γ • b)).val
  transport : ∀ (γ : G) b x, γ • (realise b x).val = (realise (γ • b) ((lift γ b).hom x)).val
  full : ∀ b c (e : MarkedCurve.Iso (obj b).val (obj c).val),
    ∃! γ : G, γ • b = c ∧ ∀ x, γ • (realise b x).val = (realise c (e.hom x)).val

attribute [instance] CurvePatch.topB CurvePatch.chartsB CurvePatch.analyticB
  CurvePatch.topT CurvePatch.chartsT CurvePatch.analyticT CurvePatch.grp CurvePatch.fin
  CurvePatch.baseAction CurvePatch.totalAction

namespace CurvePatch
variable (P Q : CurvePatch g n)

def base (b : P.B) : StableClasses g n := DMcoarsePoint _ (P.obj b)
def total (z : P.T) : PointedClasses g n :=
  Quotient.mk _ ⟨P.obj (P.F.proj z), (P.realise _).symm ⟨z,rfl⟩⟩

theorem over (z : P.T) :
    UniversalCurve.coarseProjQuot (markedRelation g n) (P.total z) = P.base (P.F.proj z) := rfl

/-- Local lifts of changes of charts carry the markings and the chosen
isomorphism on the central fibre. The entire fibre over the base overlap
is used, not just one neighborhood of one point on the curve. -/
def compatible : Prop :=
  ∀ b c (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val),
    ∃ (f : PartialHomeomorph P.B Q.B) (u : PartialHomeomorph P.T Q.T),
      b ∈ f.source ∧ f b = c ∧ u.source = P.F.proj ⁻¹' f.source ∧
      u.target = Q.F.proj ⁻¹' f.target ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f f.source ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f.symm f.target ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω u u.source ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω u.symm u.target ∧
      (∀ x, u (P.realise b x).val = (Q.realise c (e.hom x)).val) ∧
      (∀ a ∈ f.source, ∃ i : MarkedCurve.Iso (P.obj a).val (Q.obj (f a)).val,
        ∀ x, u (P.realise a x).val = (Q.realise (f a) (i.hom x)).val)

/-- Actual total-space topology, transported to the dependent sum. -/
def asFamily : CurveFamily g n P.B where
  obj b := (P.obj b).val
  space := TopologicalSpace.induced (fun z : Σ b : P.B, (P.obj b).val.curve.C =>
    (P.realise z.1 z.2).val) inferInstance
  proj_cont := by
    let f := fun z : Σ b : P.B, (P.obj b).val.curve.C => (P.realise z.1 z.2).val
    letI := TopologicalSpace.induced f inferInstance
    have hf : Continuous f := continuous_induced_dom
    have he : P.F.proj ∘ f = Sigma.fst := funext fun z => (P.realise z.1 z.2).property
    have hc := P.F.proj_continuous.comp hf
    rw [he] at hc
    exact hc
  fibre_top := by
    intro b
    let f := fun z : Σ a : P.B, (P.obj a).val.curve.C => (P.realise z.1 z.2).val
    letI := TopologicalSpace.induced f inferInstance
    have h : Topology.IsEmbedding (fun x => (P.realise b x).val) :=
      Topology.IsEmbedding.subtypeVal.comp (P.realise b).isEmbedding
    exact Topology.IsEmbedding.of_comp (by
      apply continuous_induced_rng.mpr
      exact h.continuous) continuous_induced_dom h
  sections := by
    intro i
    apply continuous_induced_rng.mpr
    change Continuous (fun b => (P.realise b ((P.obj b).val.mark i)).val)
    simp only [P.mark]
    exact P.F.mark_continuous i

end CurvePatch

/-- A choice of metrics on both coarse spaces at every type.
All topology and compatibility assertions are made separately. -/
structure CurveMetrics where
  curves : ∀ g n, MetricSpace (StableClasses g n)
  points : ∀ g n, MetricSpace (PointedClasses g n)

/-- Universal curve identification as a homeomorphism over the base, using
the image of the last section even at collisions (Def. 9.1.1). -/
def lastSectionComparison (D : CurveMetrics) (g n : ℕ) : Prop :=
  letI := D.curves g (n+1)
  letI := D.points g n
  ∃ e : StableClasses g (n+1) ≃ₜ PointedClasses g n, ∀ A : StableMarked g (n+1),
    ∀ s : Stabilization (n := n) (r := 1) A.val,
      e (DMcoarsePoint _ A) = Quotient.mk _ (lastImage A s) ∧
      UniversalCurve.coarseProjQuot _ (e (DMcoarsePoint _ A)) = DMcoarsePoint _ s.target

def patchTopology (D : CurveMetrics) (P : CurvePatch g n) : Prop :=
  letI := D.curves g n
  letI := D.points g n
  Continuous P.base ∧ IsOpenMap P.base ∧ Continuous P.total ∧ IsOpenMap P.total ∧
    (∀ b c, P.base b = P.base c ↔ ∃ γ : P.G, γ • b = c) ∧
    ∀ z w, P.total z = P.total w ↔ ∃ γ : P.G, γ • z = w

/-- All choices of marks leave the same uncontracted stable object here.
This is the constant-target case of Def. 9.1.3. The representatives of
the nearby curves are existentially quantified before forgetting. -/
def pointedImage (A : StableMarked g n) : Set (PointedClasses g n) :=
  Set.range (fun z : A.val.curve.C =>
    (Quotient.mk (UniversalCurve.setoid (markedRelation g n)) ⟨A,z⟩))

def rigidCurveBalls (D : CurveMetrics) (A : StableMarked g n) (ρ : Rigidification A.val) :
    Set (Set (StableClasses g n)) :=
  letI := D.points g (n+ρ.ℓ)
  let centre : StableMarked g (n+ρ.ℓ) := ⟨_,ρ.stable⟩
  {U | ∃ ε : ℝ, 0 < ε ∧ U = {y | ∃ B : StableMarked g (n+ρ.ℓ),
    ∃ hs : IsStable (markedRelation g n) (dropAux (n := n) (r := ρ.ℓ) B.val),
      DMcoarsePoint (markedRelation g n) ⟨_,hs⟩ = y ∧
      Metric.hausdorffDist (pointedImage B) (pointedImage centre) < ε}}

/-- A geometric comparison at every representative and every choice of
auxiliary labels. The finite subcover and separation tests use the union. -/
def rigidCurveComparison (D : CurveMetrics) (g n : ℕ) : Prop :=
  letI := D.curves g n
  let N := fun x : StableClasses g n =>
    {U | ∃ A : StableMarked g n, DMcoarsePoint _ A = x ∧
      ∃ ρ : Rigidification A.val, U ∈ rigidCurveBalls D A ρ}
  (∀ A : StableMarked g n, Nonempty (Rigidification A.val)) ∧
  (∀ A : StableMarked g n, ∀ ρ : Rigidification A.val, ∀ U : Set (StableClasses g n),
    DMcoarsePoint _ A ∈ interior U ↔ ∃ V ∈ rigidCurveBalls D A ρ, V ⊆ U) ∧
  BasisLaws N ∧ presentsBasis N ∧ basisSeparated N ∧ basisCompact N

/-- Every centre has a chart, with orbifold transition maps and an actual
family of curves. Both spaces have their compact Hausdorff topologies. -/
def atlasComparison (D : CurveMetrics) (P : StableClasses g n → CurvePatch g n) : Prop :=
  letI := D.curves g n
  letI := D.points g n
  CompactSpace (StableClasses g n) ∧ T2Space (StableClasses g n) ∧
  CompactSpace (PointedClasses g n) ∧ T2Space (PointedClasses g n) ∧
  Continuous (UniversalCurve.coarseProjQuot (markedRelation g n)) ∧
  (∀ x, x ∈ Set.range (P x).base ∧ patchTopology D (P x)) ∧
  (∀ x y, (P x).compatible (P y)) ∧
  ∀ A : StableMarked g n, IsCompact (pointedImage A) ∧
    UniversalCurve.coarseFibreStatement (markedRelation g n) A

/-- DM03 with variable-dimensional charts. Fixing the ordering comparison
and the central isomorphism prevents a false uniqueness claim on orbits. -/
structure LabelLift (P : CurvePatch g (n+ℓ)) (Q : CurvePatch g (n+r)) where
  b : P.B
  y : Fin r → (P.obj b).val.curve.C
  legal : legalMarks (P.obj b).val.curve.ν (newLabels (n := n) (ℓ := ℓ) (P.obj b).val y)
  c : Q.B
  order : Equiv.Perm (Fin r)
  iso : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := ℓ) (P.obj b).val y legal)
    (reindex (Q.obj c).val order)

abbrev PatchLabels (P : CurvePatch g n) (r : ℕ) := Σ b : P.B, Fin r → (P.obj b).val.curve.C

def localRemarking (P : CurvePatch g (n+ℓ)) (Q : CurvePatch g (n+r)) : Prop :=
  let A := LabelLift (n := n) (ℓ := ℓ) (r := r) P Q
  let param : A → PatchLabels P r := fun a => ⟨a.b,a.y⟩
  letI : TopologicalSpace (PatchLabels P r) := TopologicalSpace.induced
    (fun y => (y.1, fun i => (P.realise y.1 (y.2 i)).val)) inferInstance
  ∃ t : TopologicalSpace A, letI := t
    let E := Σ a : A, (P.obj a.b).val.curve.C
    letI : TopologicalSpace E := TopologicalSpace.induced
      (fun z => (z.1,(P.realise z.1.b z.2).val)) inferInstance
    IsLocalHomeomorph param ∧ (∀ a, UniqueLocalLift param a) ∧
    Continuous (fun a : A => a.c) ∧
    @Continuous _ (Equiv.Perm (Fin r)) t ⊥ (fun a : A => a.order) ∧
    Continuous (fun z : E => (Q.realise z.1.c (z.1.iso.hom z.2)).val)

/-- The variable-dimensional analogue of (B.1.3), footnotes 31 and 32.
Patches are chosen simultaneously to make overlap and remarking conditions
refer to the same actual families. -/
abbrev CurveCharts := ∀ (g n : ℕ), stableRange g n → StableClasses g n → CurvePatch g n

def forgetComparison (D : CurveMetrics) (A : CurveCharts) (g n r : ℕ)
    (_h : stableRange g n) (k : stableRange g (n+r)) : Prop :=
  letI := D.curves g n
  letI := D.curves g (n+r)
  (∀ σ : Equiv.Perm (Fin r), Continuous (reorderClass (g := g) (n := n) σ)) ∧
  (∃ f : StableClasses g (n+r) → StableClasses g n, Continuous f ∧
    (∀ B : StableMarked g (n+r), ∀ s : Stabilization (n := n) (r := r) B.val,
      f (DMcoarsePoint _ B) = DMcoarsePoint _ s.target) ∧
    (∀ σ : Equiv.Perm (Fin r), f ∘ reorderClass (g := g) (n := n) σ = f) ∧
    ∀ x : StableClasses g (n+r), let P := A g (n+r) k x
      ∃ s : FamilyStabilization (n := n) (r := r) P.asFamily,
        ∀ b, f (P.base b) = DMcoarsePoint _ (s.stab b).target) ∧
  ForgetStabilizeStatement g n r

theorem localChoices_cofinal {M : Type*} [TopologicalSpace M] {x : M}
    {N P : Set (Set M)}
    (hN : ∀ U, x ∈ interior U ↔ ∃ V ∈ N, V ⊆ U)
    (hP : ∀ U, x ∈ interior U ↔ ∃ V ∈ P, V ⊆ U) :
    (∀ U ∈ N, ∃ V ∈ P, V ⊆ U) ∧ (∀ V ∈ P, ∃ U ∈ N, U ⊆ V) :=
  ⟨fun U hu => (hP U).mp ((hN U).mpr ⟨U,hu,Set.Subset.rfl⟩),
   fun V hv => (hN V).mp ((hP V).mpr ⟨V,hv,Set.Subset.rfl⟩)⟩

theorem rigidChoice_independent (D : CurveMetrics) (h : rigidCurveComparison D g n)
    (A B : StableMarked g n) (e : DMcoarsePoint _ A = DMcoarsePoint _ B)
    (ρ : Rigidification A.val) (σ : Rigidification B.val) :
    (∀ U ∈ rigidCurveBalls D A ρ, ∃ V ∈ rigidCurveBalls D B σ, V ⊆ U) ∧
    (∀ V ∈ rigidCurveBalls D B σ, ∃ U ∈ rigidCurveBalls D A ρ, U ⊆ V) := by
  letI := D.curves g n
  have ha := h.2.1 A ρ
  rw [e] at ha
  exact localChoices_cofinal ha (h.2.1 B σ)

/-- Def. 9.1.3. To be applied to the actual stable maps in a fixed class
by GW03. No assertion about arbitrary families follows from this definition. -/
def stableImageTests {M : Type} (rig : ∀ x : M, Set (RigidifiedFamily M x)) : Prop :=
  (∀ x, (rig x).Nonempty) ∧
  (∀ x, ∀ F ∈ rig x, ∀ G ∈ rig x, mutuallyCofinal F.neighborhoods G.neighborhoods) ∧
  nearRefines (imageBases rig) ∧ basisSeparated (imageBases rig) ∧ basisCompact (imageBases rig)

theorem stableImageTests.realize {M : Type} {rig : ∀ x : M, Set (RigidifiedFamily M x)}
    (h : stableImageTests rig) :
    GromovTopologyStatement M rig ∧
      ∃ t : TopologicalSpace M, @CompactSpace M t ∧ @T2Space M t ∧
        ∀ x, ∀ F ∈ rig x, ∀ U, x ∈ @interior M t U ↔ ∃ V ∈ F.neighborhoods, V ⊆ U := by
  obtain ⟨hne,hc,hl,hs,hk⟩ := h
  have ha := NeighborhoodSystem.gromov hne hc
  have hn : BasisLaws (imageBases rig) := ⟨ha.nonempty,ha.contains,ha.filtered,hl⟩
  letI := basisTopology _ hn
  have hb := basisTopology_presents hn
  refine ⟨imageTopology_of_refinement hne hc hl, basisTopology _ hn,
    hb.compact_iff.mpr hk,hb.t2_iff.mpr hs,?_⟩
  intro x F hF U
  rw [hb x U]
  constructor
  · rintro ⟨V,hv,hV⟩
    obtain ⟨G,hG,hgv⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨W,hw,hW⟩ := (hc x G hG F hF).1 V hgv
    exact ⟨W,hw,hW.trans hV⟩
  · rintro ⟨V,hv,hV⟩
    exact ⟨V,Set.mem_iUnion₂.mpr ⟨F,hF,hv⟩,hV⟩

/-- The comparison for a nonempty list of thickenings, footnote 34, and
local models B.1 and C.1.5. For C.1.5 the ambient space uses the circle
replacement at each unresolved end and the graphs include their limiting
orbits. The additional coordinates are compared in their own topology.
No compactness or separation of an arbitrary thickening is asserted. -/
def localGraphComparison {M E Y : Type} [TopologicalSpace M] [TopologicalSpace E]
    [MetricSpace Y] (image : M → Set Y) (coord : M → E) : Prop :=
  (∀ x, IsCompact (image x) ∧ (image x).Nonempty) ∧
    presentsBasis (thickenedNeighborhood image coord)

/-- Footnote 34: compact nonempty graphs give the nearby-centre property
by the Hausdorff triangle inequality. No property of the solution set
as a whole is used here. -/
theorem graphBasisLaws {M E Y : Type} [TopologicalSpace E] [MetricSpace Y]
    (image : M → Set Y) (coord : M → E)
    (h : ∀ x, IsCompact (image x) ∧ (image x).Nonempty) :
    BasisLaws (thickenedNeighborhood image coord) := by
  have a := thickenedNeighborhood_system image coord (fun x => (h x).1)
  refine ⟨a.nonempty,a.contains,a.filtered,?_⟩
  rintro x _ ⟨B,⟨ε,hε,rfl⟩,V,hV,rfl⟩
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hV
  refine ⟨image ⁻¹' hausdorffBall (image x) ε ∩ coord ⁻¹' W,
    ⟨_,⟨ε,hε,rfl⟩,W,ho.mem_nhds hx,rfl⟩,?_⟩
  rintro y ⟨⟨_,hy⟩,hwy⟩
  let δ := ε - Metric.hausdorffDist (image y) (image x)
  refine ⟨image ⁻¹' hausdorffBall (image y) δ ∩ coord ⁻¹' W,
    ⟨_,⟨δ,sub_pos.mpr hy,rfl⟩,W,ho.mem_nhds hwy,rfl⟩,?_⟩
  rintro z ⟨⟨hz,hzy⟩,hwz⟩
  have hf := Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded
    (h y).2 (h x).2 (h y).1.isBounded (h x).1.isBounded
  exact ⟨⟨hz,lt_of_le_of_lt (Metric.hausdorffDist_triangle' hf)
    (lt_sub_iff_add_lt.mp hzy)⟩, hw hwz⟩

theorem graphTopologyUnique {M E Y : Type} [TopologicalSpace E] [MetricSpace Y]
    (image : M → Set Y) (coord : M → E)
    (h : ∀ x, IsCompact (image x) ∧ (image x).Nonempty) :
    ThickenedTopologyStatement image coord := by
  obtain ⟨t,ht,hu⟩ := basis_existsUnique.mp (graphBasisLaws image coord h)
  refine ⟨t,fun x => ⟨fun U => mem_interior_iff_mem_nhds.symm.trans (ht x U)⟩,?_⟩
  exact fun t' h' => hu t' (fun x U => mem_interior_iff_mem_nhds.trans ((h' x).mem_iff' U))

/-- For one fixed simplex, Def. 7.2.1(ii,iv,v). The two endpoint sets can
differ. The stratum set is the one computed from the possible decompositions.
Support counts outgoing labels, not individual trajectory points. -/
def trajectorySupportTests {P Q : Type*} (a : P → ℝ) (b : Q → ℝ)
    (X : P → Q → Type*) (strata : P → Q → Type*) : Prop :=
  (∀ p q, Finite (strata p q)) ∧
  (∀ p L, {q | Nonempty (X p q) ∧ b q < a p + L}.Finite) ∧
  ∃ B : ℝ, ∀ p q, Nonempty (X p q) → B ≤ b q - a p

/-- A criterion for the topology on *all* trajectories for fixed data,
including broken trajectories and bubbles. HF03 must construct this
system from its representatives. The separate support finiteness test
uses indices meeting the prescribed action bound (Def. 10.2.3(iv)). -/
def trajectoryTopologyTests {M : Type*} (N : M → Set (Set M)) : Prop :=
  BasisLaws N ∧ basisCompact N ∧ basisSeparated N

theorem trajectoryTopologyTests.iff_exists {M : Type*} (N : M → Set (Set M)) :
    trajectoryTopologyTests N ↔
      ∃ t : TopologicalSpace M, @presentsBasis M t N ∧ @CompactSpace M t ∧ @T2Space M t := by
  constructor
  · rintro ⟨h,hc,hs⟩
    letI := basisTopology N h
    have hp := basisTopology_presents h
    exact ⟨basisTopology N h,hp,hp.compact_iff.mpr hc,hp.t2_iff.mpr hs⟩
  · rintro ⟨t,h,hc,hs⟩
    letI := t
    exact ⟨h.laws,h.compact_iff.mp hc,h.t2_iff.mp hs⟩

/-- Transparent list of DM obligations. The existential witnesses carry
the geometry. In particular no orbifold or compactness is an input.
Remarking is allowed even when the retained type is (0,2), whereas the
stabilization target must always be stable. -/
def CurveFamilies : Prop :=
  (∀ g n, ∀ C : MarkedCurve g n, Nonempty (Rigidification C)) ∧
  ∃ (D : CurveMetrics) (A : CurveCharts),
    (∀ g n (h : stableRange g n),
      atlasComparison D (A g n h) ∧ lastSectionComparison D g n ∧
      UniversalProjectionStatement g n ∧ rigidCurveComparison D g n) ∧
    (∀ g n r (h : stableRange g n) (k : stableRange g (n+r)),
      forgetComparison D A g n r h k) ∧
    (∀ g n ℓ r (h : stableRange g (n+ℓ)) (k : stableRange g (n+r)) x y,
      localRemarking (n := n) (ℓ := ℓ) (r := r) (A g (n+ℓ) h x) (A g (n+r) k y))

end ImplicitAtlas.Full.DM
end

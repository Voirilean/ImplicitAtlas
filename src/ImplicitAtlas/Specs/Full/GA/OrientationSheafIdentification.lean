import ImplicitAtlas.Specs.Full.GA.OrientationSystem

/-! # The sheaf-isomorphism condition on the regular zero sets (card VO01SH)

Pardon, arXiv:1309.2370v6, Definition 4.1.3 (p. 35), §3.1.1 (ix), Definition A.1.2–3 and A.6.2.

Definition 4.1.3 asks for an isomorphism of *sheaves*
`ψ_{∅I}^* o_{X,A} ≅ o_{X_I^reg} ⊗ o_{E_I}^∨` over the regular zero set `(s_I|X_I^reg)^{-1}(0)`.
`OrientationIdentification` (GA, `OrientationSystem.lean`) only records its stalks `e I x y`.
This file makes the sheaf condition precise: `e` and `e⁻¹` map *local sections* to local sections.

* The regular zero set is the graph `RegularZero A I = {(x, y) | Foot ∅ I y (base x)}`, with the two
  projections `pr₁ : → X` and `pr₂ : → X_I^reg`.
* A local section of the left sheaf `pr₁^* o_X` over `S` is a family `s z ∈ (o_X)_{pr₁ z}` which is
  locally, on an open neighborhood in the regular zero graph around each `z₀`, the family of germs
  (`HA.openGerm`) of one open section of `O.openModule`. Different sheets over the same base
  point need not carry identical germ values.
* A local section of the right sheaf `Hom(o_E, pr₂^* o_reg)` over `S` is a family of homomorphisms
  `o_E → (o_reg)_{pr₂ z}` (`chartLine`) which is locally given by an actual relative cycle
  (`ReliefCycle`) of the K-complex `[C_{n-1-•}(∂X^reg, ∂X^reg ∖ K) → C_{n-•}(X^reg, X^reg ∖ K)]`
  of (A.6.7) (this is the complex whose `H^0` computes `o_{M} = j_* o_{M ∖ ∂M}`, A.6.5), with the
  relation `ReliefCycle.Represents` between a relative cycle and a value of `chartLine`:
  at an interior point the class of the `(X^reg, X^reg ∖ x)`-part of the cycle (restriction of the
  relative class to the point); at a boundary point the class of the `(∂X^reg, ∂X^reg ∖ x)`-part,
  i.e. the (A.6.3) connecting homomorphism (outward normal first).  One and the same cycle
  determines the values at the interior and the boundary points of its neighbourhood, so the
  compatibility across the boundary is part of the definition.

**Sign / normal convention.**  The relative cycles are the 0-cycles of the mapping cone
(convention A.0.2, `kCone`/`boundaryReliefComplex` of the HA06 interface) of
`C_{n-1-•}(∂X^reg, ∂X^reg ∖ K) → C_{n-•}(X^reg, X^reg ∖ K)`: a pair `(a, b)` with `∂a = 0`,
`∂b = -ι_* a`.  The boundary value at a boundary point is the class of `a` restricted to the
point (the boundary part of the cone, the outward normal being the first vector of the cone
convention A.6.3); if one chooses the opposite convention for the connecting homomorphism the
identification `Φ` of `StalkIdentificationByRelief` changes by the sign `-1` on the boundary line
only, and nothing else in this file changes.

**What is proved here** (small interface lemmas only): `isPulledBackSection_germ`,
`IsPulledBackSection.comap`, `openStalk_regularOrientation`.  **What is only stated** (propositions
for later cards): `ReliefCyclesComputeSections`, `StalkIdentificationByRelief` (A.6.2–A.6.5),
`PsiSheafIsomorphism` (Def. 4.1.3 as an abstract isomorphism of sheaves),
`SheafIdentificationGivesSheafIsomorphism`, `SheafIsomorphismGivesSheafIdentification`.

Nothing here asserts existence of `e`, `IsOrientation` or uniqueness (card VO01). -/

open CategoryTheory TopologicalSpace
noncomputable section
namespace ImplicitAtlas.Full.GA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

/-! ### The regular zero set and its two projections -/

section RegularZeroSet
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-- The regular zero set of the chart `X_I` seen over `X`: the graph of `ψ_{∅I}` over the regular
points, `{(x, y) | y ∈ X_I^reg, Foot ∅ I y (base x)}` (the subspace of `X × X_I^reg` of pairs of
corresponding points). -/
structure RegularZero (A : Atlas X ι d) (I : Finset ι) where
  base : X
  chart : A.Regular I
  foot : Foot A.transitions ∅ I chart.val (A.base base)

variable (A : Atlas X ι d) (I : Finset ι)

/-- The product topology on the graph. -/
instance : TopologicalSpace (RegularZero A I) :=
  TopologicalSpace.induced (fun z : RegularZero A I => (z.base, z.chart)) inferInstance

theorem RegularZero.continuous_toProd :
    Continuous (fun z : RegularZero A I => (z.base, z.chart)) := continuous_induced_dom

/-- The projection `ψ_{∅I}`-side `pr₁ : (s_I|X_I^reg)^{-1}(0) → X`. -/
def RegularZero.pr₁ : C(RegularZero A I, X) :=
  ⟨RegularZero.base, continuous_fst.comp (RegularZero.continuous_toProd A I)⟩

/-- The projection `pr₂ : (s_I|X_I^reg)^{-1}(0) → X_I^reg`. -/
def RegularZero.pr₂ : C(RegularZero A I, A.Regular I) :=
  ⟨RegularZero.chart, continuous_snd.comp (RegularZero.continuous_toProd A I)⟩

/-- The regular zero graph is the regular subset of the actual zero set of the
obstruction coordinates. On this subset the first projection is the given footprint. -/
def RegularZero.graphHomeomorph :
    {y : ↥(extraZero A.charts ∅ I) // y.val ∈ A.charts.reg I} ≃ₜ RegularZero A I where
  toFun z := ⟨A.base.symm (A.transitions.psi ∅ I (Finset.empty_subset I) z.val).val,
    ⟨z.val.val,z.property⟩,
    ⟨Finset.empty_subset I,z.val.property,(A.base.apply_symm_apply _).symm⟩⟩
  invFun z := ⟨⟨z.chart.val,z.foot.mem_extraZero A.transitions⟩,z.chart.property⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro z
    obtain ⟨x,y,p⟩ := z
    obtain ⟨h,hz,hf⟩ := p
    change (⟨A.base.symm (A.transitions.psi ∅ I (Finset.empty_subset I) ⟨y.val,hz⟩).val,y,_⟩ : RegularZero A I) =
      ⟨x,y,_⟩
    have he : A.base.symm (A.transitions.psi ∅ I (Finset.empty_subset I) ⟨y.val,hz⟩).val = x :=
      (congrArg A.base.symm hf).trans (A.base.symm_apply_apply x)
    cases he
    rfl
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply Continuous.prod_mk
    · exact A.base.symm.continuous.comp (continuous_subtype_val.comp
        ((A.transitions.cont ∅ I (Finset.empty_subset I)).comp continuous_subtype_val))
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp (RegularZero.pr₂ A I).continuous).subtype_mk _).subtype_mk _

/-- The first projection is open: the regular subset is open in the zero
set, the actual footprint map is open, and the footprint inclusion is open. -/
theorem RegularZero.pr₁_isOpenMap : IsOpenMap (RegularZero.pr₁ A I) := by
  let E := RegularZero.graphHomeomorph A I
  have ho : IsOpen {y : ↥(extraZero A.charts ∅ I) | y.val ∈ A.charts.reg I} :=
    (A.reg_open I).preimage continuous_subtype_val
  let f := fun z : {y : ↥(extraZero A.charts ∅ I) // y.val ∈ A.charts.reg I} =>
    A.base.symm (A.transitions.psi ∅ I (Finset.empty_subset I) z.val).val
  have hf : IsOpenMap f :=
    A.base.symm.isOpenMap.comp ((A.charts.foot_open ∅ I (Finset.empty_subset I)).isOpenMap_subtype_val.comp
      ((A.transitions.opn ∅ I (Finset.empty_subset I)).comp ho.isOpenMap_subtype_val))
  convert hf.comp E.symm.isOpenMap using 1
  funext z
  exact congrArg RegularZero.base (E.apply_symm_apply z).symm

end RegularZeroSet

/-! ### Local sections of the left sheaf `pr₁^* o_X` -/

section LeftSections
variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] (O : OrientationSystem X R)

 /-- A family `s t ∈ (o_X)_{f t}` is a section of the inverse image iff
around each source point it is represented on an open source neighborhood
by a single open section of the base sheaf. The source neighborhood may
be strictly smaller than the full inverse image of the base open. This is
the locality of the sheafification in Pardon Def. A.3.5. -/
def IsPulledBackSection {T : Type} [TopologicalSpace T] (f : T → X)
    (s : ∀ t : T, O.fiber (f t)) : Prop :=
  ∀ t, ∃ (W : Opens T) (_ : t ∈ W) (V : Opens X)
      (h : ∀ t' : W, f t'.val ∈ V) (a : O.openModule.obj V),
      ∀ t' : W, s t'.val = HA.openGerm O.openModule V (f t'.val) (h t') a

/-- On a subspace inclusion the two local representation criteria agree. -/
theorem isPulledBackSection_val_iff (K : Set X) (s : ∀ x : ↥K, O.fiber x.val) :
    IsPulledBackSection O (Subtype.val : ↥K → X) s ↔ IsSection O K s := by
  constructor
  · intro h x
    obtain ⟨W,hW,V,hV,a,ha⟩ := h x
    obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.mp W.isOpen
    let U' : Opens X := ⟨U,hU⟩
    have hx : x.val ∈ U := by
      exact Eq.mpr (congrArg (fun S : Set ↥K => x ∈ S) hpre) hW
    let UV := V ⊓ U'
    refine ⟨UV,⟨hV ⟨x,hW⟩,hx⟩,O.openModule.res V UV inf_le_left a,?_⟩
    intro y hy
    have hyW : y ∈ W := by
      exact Eq.mp (congrArg (fun S : Set ↥K => y ∈ S) hpre) hy.2
    rw [HA.openGerm_res]
    exact ha ⟨y,hyW⟩
  · intro h x
    obtain ⟨V,hx,a,ha⟩ := h x
    let W := Opens.comap (⟨Subtype.val,continuous_subtype_val⟩ : C(↥K,X)) V
    exact ⟨W,hx,V,fun y => y.property,a,fun y => ha y.val y.property⟩

/-- Pulling back along a continuous map preserves local representation. -/
theorem IsPulledBackSection.comap {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
    {f : T → X} {s : ∀ t : T, O.fiber (f t)}
    (h : IsPulledBackSection O f s) (g : T' → T) (hg : Continuous g) :
    IsPulledBackSection O (fun t => f (g t)) (fun t => s (g t)) := by
  intro t
  obtain ⟨W,ht,V,hV,a,ha⟩ := h (g t)
  let W' := Opens.comap (⟨g,hg⟩ : C(T',T)) W
  exact ⟨W',ht,V,fun u => hV ⟨g u.val,u.property⟩,a,
    fun u => ha ⟨g u.val,u.property⟩⟩

/-- The germs of one open section give a pullback section over its inverse image. -/
theorem isPulledBackSection_germ {T : Type} [TopologicalSpace T] (f : T → X)
    (V : Opens X) (a : O.openModule.obj V) :
    IsPulledBackSection O (fun t : {t : T // f t ∈ V} => f t.1)
      (fun t => HA.openGerm O.openModule V (f t.1) t.2 a) := by
  intro t
  exact ⟨⊤,Set.mem_univ _,V,fun u => u.val.property,a,fun _ => rfl⟩

end LeftSections

/-! ### Relative cycles of the orientation complex of the regular chart (A.6.5, A.6.7) -/

section Relief
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) (I : Finset ι) {R : Type} [CommRing R]

/-- The class of a chain `b ∈ P_k` with `∂ b = 0`, in `H_k(P)`. -/
def chainClass (P : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (b : ↥(P.X k))
    (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0) : ↥(P.homology k) :=
  (P.homologyπ k).hom
    ((P.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(P.X k) b))
      ((ComplexShape.down ℕ).next k) rfl (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        simp [hb])).hom 1)

/-- `v` is the homology class of the chain `b`. -/
def IsClassOf (P : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (b : ↥(P.X k))
    (v : ↥(P.homology k)) : Prop :=
  ∃ h : P.d k ((ComplexShape.down ℕ).next k) b = 0, v = chainClass P k b h

/-- The boundary `∂X_I^reg` of the regular locus of the chart, as a subset. -/
def bdSet : Set (A.Regular I) := {y | y.val ∈ A.charts.bd I}

/-- The identification of the subset `∂X_I^reg` with the subtype `BoundaryRegular` used by
`boundaryLine`. -/
def bdSetIdent : C(↥(bdSet A I), BoundaryRegular A I) :=
  ⟨fun y => ⟨y.1, y.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The inclusion `∂X^reg → X^reg`. -/
def bdSetIncl : C(↥(bdSet A I), A.Regular I) := ⟨Subtype.val, continuous_subtype_val⟩

/-- `K ∩ ∂X^reg` inside the boundary. -/
def reliefBdSet (K : KSet (A.Regular I)) : Set ↥(bdSet A I) := bdSetIncl A I ⁻¹' K.1

/-- A relative cycle on the compact set `K`, an element of `Z^0` of the cone
`[C_{n-1-•}(∂X^reg, ∂X^reg ∖ K) → C_{n-•}(X^reg, X^reg ∖ K)]` of (A.6.7) with `n = regDim A I`
(the complex `boundaryReliefComplex` of HA06, for the regular chart): a pair `(a, b)` of a boundary
chain `a ∈ C_{n-1}(∂X^reg, ∂X^reg ∖ K)` and a chain `b ∈ C_n(X^reg, X^reg ∖ K)` with `∂a = 0` and
`∂b = -ι_* a`, the signs of the cone convention of HA01 (A.0.2). -/
structure ReliefCycle (R : Type) [CommRing R] (K : KSet (A.Regular I)) where
  bdChain : ↥((HA.singularPair R (reliefBdSet A I K)ᶜ).X (regDim A I - 1))
  chain : ↥((HA.singularPair R K.1ᶜ).X (regDim A I))
  bd_closed : (HA.singularPair R (reliefBdSet A I K)ᶜ).d (regDim A I - 1)
    ((ComplexShape.down ℕ).next (regDim A I - 1)) bdChain = 0
  boundary_eq : (HA.singularPair R K.1ᶜ).d (regDim A I) (regDim A I - 1) chain =
    -((HA.pairMap R (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I) (fun _ hy => hy)).f
      (regDim A I - 1) bdChain)

variable {A I} {K : KSet (A.Regular I)}

theorem mapsTo_compl_singleton (z : A.Regular I) (hz : z ∈ K.1) :
    Set.MapsTo (ContinuousMap.id (A.Regular I)) K.1ᶜ ({z}ᶜ : Set (A.Regular I)) := by
  intro y hy hyz
  have h : y = z := Set.mem_singleton_iff.mp hyz
  exact hy (h ▸ hz)

theorem mapsTo_bd_singleton (z : A.Regular I) (hzbd : z.val ∈ A.charts.bd I) (hz : z ∈ K.1) :
    Set.MapsTo (bdSetIdent A I) (reliefBdSet A I K)ᶜ
      ({⟨z, hzbd⟩} : Set (BoundaryRegular A I))ᶜ := by
  intro y hy hyz
  have hval : y.1 = z := congrArg (fun w : BoundaryRegular A I => w.1) (Set.mem_singleton_iff.mp hyz)
  exact hy (by show y.1 ∈ K.1; rw [hval]; exact hz)

/-- The interior part of the cycle at the point `z ∈ K`: its image in `C_n(X^reg, X^reg ∖ z)`
(the restriction of the relative class to the point, A.6.2). -/
def ReliefCycle.pointChain (c : ReliefCycle A I R K) (z : A.Regular I) (hz : z ∈ K.1) :
    ↥((HA.singularPair R ({z}ᶜ : Set (A.Regular I))).X (regDim A I)) :=
  (HA.pairMap R K.1ᶜ ({z}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
    (mapsTo_compl_singleton z hz)).f (regDim A I) c.chain

/-- The boundary part of the cycle at a boundary point `z ∈ K`: its image in
`C_{n-1}(∂X^reg, ∂X^reg ∖ z)`. -/
def ReliefCycle.pointBdChain (c : ReliefCycle A I R K) (z : A.Regular I)
    (hzbd : z.val ∈ A.charts.bd I) (hz : z ∈ K.1) :
    ↥((HA.singularPair R ({⟨z, hzbd⟩} : Set (BoundaryRegular A I))ᶜ).X (regDim A I - 1)) :=
  (HA.pairMap R (reliefBdSet A I K)ᶜ ({⟨z, hzbd⟩} : Set (BoundaryRegular A I))ᶜ
    (bdSetIdent A I) (mapsTo_bd_singleton z hzbd hz)).f (regDim A I - 1) c.bdChain

open Classical in
/-- The relation between a relative cycle and a value `v` of `chartLine` at a point `z ∈ K`:
at an interior point `v` is the class in `H_n(X^reg, X^reg ∖ z)` of the restriction of `b` to the
point; at a point of the boundary `v` is the class in `H_{n-1}(∂X^reg, ∂X^reg ∖ z)` of the
restriction of `a` to the point (the (A.6.3) connecting homomorphism: the boundary part of the
cycle, with the outward normal first as in the cone of (A.6.7)). -/
def ReliefCycle.Represents (c : ReliefCycle A I R K) (z : A.Regular I) (hz : z ∈ K.1)
    (v : ↥(chartLine A I z R)) : Prop :=
  if hb : z.val ∈ A.charts.bd I then
    IsClassOf (HA.singularPair R ({⟨z, hb⟩} : Set (BoundaryRegular A I))ᶜ) (regDim A I - 1)
      (c.pointBdChain z hb hz) ((eqToHom (chartLine_of_bd A I z hb R)).hom v)
  else
    IsClassOf (HA.singularPair R ({z}ᶜ : Set (A.Regular I))) (regDim A I)
      (c.pointChain z hz) ((eqToHom (chartLine_of_not_bd A I z hb R)).hom v)

end Relief

/-! ### Local sections of the right sheaf and the sheaf condition -/

section Identification
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) (I : Finset ι) (R : Type) [CommRing R]

/-- A family `t z : o_E → (o_reg)_{pr₂ z}` over a subset `S` of the regular zero set is a local
section of the right sheaf `Hom(o_E, pr₂^* o_reg)` iff around every `z₀ ∈ S` there is a compact
neighbourhood `K` of `pr₂ z₀` in `X_I^reg` such that for each `w ∈ o_E` one relative cycle
`c ∈ Z^0[C_{n-1-•}(∂X^reg, ∂X^reg ∖ K) → C_{n-•}(X^reg, X^reg ∖ K)]` represents the value
`t z w` at every `z ∈ S` with `pr₂ z ∈ K` (`ReliefCycle.Represents`: restriction to the point
`pr₂ z` of the interior part, resp. of the boundary part, of the same cycle).
The neighbourhood `K` is chosen before `w`, since `o_E` is the constant sheaf `ObsLine`
(a rank one module, finitely presented) and a section of `Hom(o_E, -)` is a compatible family
of homomorphisms. -/
def IsRegularSection (S : Set (RegularZero A I))
    (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R) : Prop :=
  ∀ z₀ : S, ∃ K : KSet (A.Regular I), z₀.1.chart ∈ interior K.1 ∧
    ∀ w : ObsLine A.lab I R, ∃ c : ReliefCycle A I R K,
      ∀ (z : S) (hz : z.1.chart ∈ K.1), c.Represents z.1.chart hz (t z w)

variable {A I R}

/-- **Condition (Def. 4.1.3) on the sheaf level**: for every `I` and every open subset `S` of the
regular zero set `(s_I|X_I^reg)^{-1}(0) = RegularZero A I`, the stalkwise isomorphisms `e`
(`OrientationIdentification`) map the local sections of the left sheaf `pr₁^* o_X` over `S`
(`IsPulledBackSection`) to local sections of the right sheaf over `S` (`IsRegularSection`),
and their inverses `e⁻¹` map the local sections of the right sheaf over `S` back to the local
sections of the left sheaf. It does not assert existence of `e`, `IsOrientation` or uniqueness. -/
def SheafIdentification (A : Atlas X ι d) (R : Type) [CommRing R] (O : OrientationSystem X R)
    (e : OrientationIdentification A R O) : Prop :=
  ∀ (I : Finset ι) (S : Set (RegularZero A I)), IsOpen S →
    (∀ s : ∀ z : S, O.fiber z.1.base,
      IsPulledBackSection O (fun z : S => z.1.base) s →
      IsRegularSection A I R S (fun z => e I z.1.base z.1.chart z.1.foot (s z))) ∧
    (∀ t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R,
      IsRegularSection A I R S t →
      IsPulledBackSection O (fun z : S => z.1.base)
        (fun z => (e I z.1.base z.1.chart z.1.foot).symm (t z)))

end Identification

/-! ### The sheaves behind the condition, and its relation to the `ψ^*`-isomorphism

The following definitions and *statements* (propositions, not axioms and not hypotheses of any
definition above) record how `SheafIdentification` relates to the isomorphism of sheaves
`ψ_{∅I}^* o_{X,A} ≅ o_{X_I^reg} ⊗ o_{E_I}^∨` of Definition 4.1.3.  They are to be proved later. -/

section SheafStatements
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) (I : Finset ι) (R : Type) [CommRing R]

/-- The orientation sheaf `o_{X_I^reg} = j_* o_{X_I^int}` of the regular locus, as an open-module
presheaf: the direct image under the inclusion of the interior of the orientation sheaf
`H_n(X ∖ •, X)` (A.6.1, A.6.5).  Its stalk at `x` is `orientationStalk A I x R`. -/
def regularOrientation : HA.OpenModule R (A.Regular I) :=
  HA.directOpen (interiorIncl A I)
    (HA.orientationOpen R (regDim A I) (InteriorRegular A I))

theorem openStalk_regularOrientation (x : A.Regular I) :
    HA.openStalk (regularOrientation A I R) x = orientationStalk A I x R := rfl

/-- The left sheaf `pr₁^* o_X = ψ_{∅I}^* o_{X,A}` on the regular zero set. -/
def leftSheaf (O : OrientationSystem X R) : HA.OpenModule R (RegularZero A I) :=
  HA.inverseOpen (RegularZero.pr₁ A I) O.openModule

/-- The right sheaf `Hom(o_{E_I}, pr₂^* o_{X_I^reg}) = pr₂^* o_{X_I^reg} ⊗ o_{E_I}^∨`
on the regular zero set; `o_{E_I}` is the constant sheaf with value `ObsLine`. -/
def rightSheaf : HA.OpenModule R (RegularZero A I) :=
  HA.internalHomOpen (HA.constantOpen (X := RegularZero A I) (ObsLine A.lab I R))
    (HA.inverseOpen (RegularZero.pr₂ A I) (regularOrientation A I R))

/-- The statement of Definition 4.1.3 as an abstract isomorphism of sheaves on every regular zero
set (the diagram categories of open modules; no compatibility with `e` is requested). -/
def PsiSheafIsomorphism (A : Atlas X ι d) (R : Type) [CommRing R] (O : OrientationSystem X R) :
    Prop :=
  ∀ I : Finset ι, Nonempty ((leftSheaf A I R O).diagram ≅ (rightSheaf A I R).diagram)

/-- **To be proved (A.6.2–A.6.5): the relief cycles compute the sections of `o_reg`.**
For a family `Φ` of stalk maps `(o_reg)_x → chartLine` (A.6.2: the restriction of the relative
class to the point at interior points; A.6.3: the connecting homomorphism at boundary points):
every open section of `o_reg` is locally represented by a relief cycle, i.e. its germs are the
point restrictions of one cycle, and every relief cycle on a compact `K` is the family of germs
of an open section on a neighbourhood of `K`. -/
def ReliefCyclesComputeSections
    (Φ : ∀ x : A.Regular I, HA.openStalk (regularOrientation A I R) x ⟶ chartLine A I x R) :
    Prop :=
  (∀ (U : Opens (A.Regular I)) (a : (regularOrientation A I R).obj U) (z₀ : A.Regular I),
      z₀ ∈ U → ∃ K : KSet (A.Regular I), z₀ ∈ interior K.1 ∧
        ∃ hKU : K.1 ⊆ U.1, ∃ c : ReliefCycle A I R K, ∀ (z : A.Regular I) (hz : z ∈ K.1),
          c.Represents z hz
            ((Φ z).hom (HA.openGerm (regularOrientation A I R) U z (hKU hz) a)))
  ∧ (∀ (K : KSet (A.Regular I)) (c : ReliefCycle A I R K), ∃ (U : Opens (A.Regular I))
      (hKU : K.1 ⊆ U.1) (a : (regularOrientation A I R).obj U),
        ∀ (z : A.Regular I) (hz : z ∈ K.1),
          c.Represents z hz
            ((Φ z).hom (HA.openGerm (regularOrientation A I R) U z (hKU hz) a)))

/-- **To be proved (A.6.2, A.6.3, A.6.5).**  The stalk maps `Φ` of `ReliefCyclesComputeSections`
exist and are isomorphisms `orientationStalk A I x R ≅ chartLine A I x R`: the identification of
the stalk of `o_{X_I^reg}` with the line of the chart (restriction of the relative class at an
interior point, connecting homomorphism with the outward normal first at a boundary point), the
one used in `OrientationIdentification`. -/
def StalkIdentificationByRelief : Prop :=
  ∃ Φ : ∀ x : A.Regular I, HA.openStalk (regularOrientation A I R) x ≅ chartLine A I x R,
    ReliefCyclesComputeSections A I R (fun x => (Φ x).hom)

/-- **To be proved (relation with the `ψ^*`-isomorphism of Def. 4.1.3).**  If the relief cycles
compute the sections of every `o_{X_I^reg}`, then a stalkwise identification `e` that satisfies
`SheafIdentification` (it and its inverse preserve local sections) is the stalkwise form of an
isomorphism of sheaves `ψ_{∅I}^* o_{X,A} ≅ o_{X_I^reg} ⊗ o_{E_I}^∨` on every regular zero set. -/
def SheafIdentificationGivesSheafIsomorphism (A : Atlas X ι d) (R : Type) [CommRing R]
    (O : OrientationSystem X R) : Prop :=
  (∀ I : Finset ι, StalkIdentificationByRelief A I R) →
    ∀ e : OrientationIdentification A R O, SheafIdentification A R O e →
      PsiSheafIsomorphism A R O

/-- **To be proved (converse).**  Under the same hypothesis, every isomorphism of sheaves
`ψ_{∅I}^* o_{X,A} ≅ o_{X_I^reg} ⊗ o_{E_I}^∨` (all `I`) has stalks forming an `e` with
`SheafIdentification`. -/
def SheafIsomorphismGivesSheafIdentification (A : Atlas X ι d) (R : Type) [CommRing R]
    (O : OrientationSystem X R) : Prop :=
  (∀ I : Finset ι, StalkIdentificationByRelief A I R) →
    PsiSheafIsomorphism A R O → ∃ e : OrientationIdentification A R O, SheafIdentification A R O e

end SheafStatements

end ImplicitAtlas.Full.GA
end


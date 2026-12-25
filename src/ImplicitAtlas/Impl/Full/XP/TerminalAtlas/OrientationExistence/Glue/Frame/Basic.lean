import ImplicitAtlas.Specs.Full.GA.OrientationExistenceParts
import ImplicitAtlas.Specs.Full.GA.OrientationSheafIdentification
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic

/-!
# The descent presheaf of the virtual orientation sheaf (Pardon Def. 4.1.3, A.1, A.6)

A section of `gluedOpen` over an open `V ⊆ X` is a family `σ x ∈ F.fibre x`, `x ∈ V`, of elements
of the algebraic fibres such that in every chart `I` the family of homomorphisms
`z ↦ F.identify I z.base z.chart z.foot (σ z.base)` is a section of
`Hom(o_E, pr₂^* o_reg)` over `{z | z.base ∈ V}` (`IsRegularSection`, i.e. it is locally computed by
relief cycles).  The compatibility of the different charts on overlaps is built in: all chart
components of `σ` are read from one fibre element by `F.identify`, which satisfies the transport,
stabilizer and normal comparison laws of `OrientationFibreData`.

No sheaf axiom and no stalk computation is proved here.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full.GA

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame

/-! ## Compact neighbourhoods in the regular locus -/

/-- A compact neighbourhood inside a given open set, read in a partial chart whose target is
locally compact. -/
theorem compact_nhd_of_chart {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace Z] (e : PartialHomeomorph Y Z) {V : Set Y} (hV : IsOpen V) {y : Y}
    (hy : y ∈ e.source) (hyV : y ∈ V) : ∃ K : Set Y, IsCompact K ∧ y ∈ interior K ∧ K ⊆ V := by
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' V) := e.isOpen_inter_preimage_symm hV
  have hyW : e y ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨e.map_source hy, by rw [Set.mem_preimage, e.left_inv hy]; exact hyV⟩
  obtain ⟨K0, hK0, hyK0, hK0W⟩ := exists_compact_subset hW hyW
  refine ⟨e.symm '' K0, hK0.image_of_continuousOn
    (e.continuousOn_symm.mono (hK0W.trans Set.inter_subset_left)), ?_, ?_⟩
  · have ho : IsOpen (e.source ∩ e ⁻¹' interior K0) := e.isOpen_inter_preimage isOpen_interior
    refine interior_maximal ?_ ho ⟨hy, hyK0⟩
    rintro w ⟨hw, hwK⟩
    exact ⟨e w, interior_subset hwK, e.left_inv hw⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hK0W hz).2

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-- Every point of the regular locus of a chart has a compact neighbourhood. -/
theorem exists_compact_nhd (A : ImplicitAtlas.Full.GA.Atlas X ι d) (I : Finset ι)
    (y : A.Regular I) : ∃ K : KSet (A.Regular I), y ∈ interior K.1 := by
  have key : ∃ K : Set (A.charts.space I), IsCompact K ∧ y.val ∈ interior K ∧
      K ⊆ A.charts.reg I := by
    rcases ImplicitAtlas.Full.GA.Impl.LineRank.projection A I y with
      ⟨m, _, e, hye, _⟩ | ⟨m, _, e, hye, _, _⟩
    · exact compact_nhd_of_chart e (A.reg_open I) hye y.property
    · haveI : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
      exact compact_nhd_of_chart e (A.reg_open I) hye y.property
  obtain ⟨K, hK, hyK, hKr⟩ := key
  refine ⟨⟨Subtype.val ⁻¹' K, ?_⟩, ?_⟩
  · rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset (by simpa using hKr)]
    exact hK
  · exact preimage_interior_subset_interior_preimage continuous_subtype_val hyK

/-! ## Classes and operations on relief cycles -/

section Class

variable {R : Type} [CommRing R] (P : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ)

theorem isClassOf_zero : IsClassOf P k 0 0 := by
  refine ⟨map_zero _, ?_⟩
  symm
  rw [ImplicitAtlas.Full.GA.Impl.ReliefStalk.chainClass_eq_zero_iff]
  exact ⟨0, map_zero _⟩

theorem isClassOf_add {b b' : P.X k} {v v' : P.homology k} (h : IsClassOf P k b v)
    (h' : IsClassOf P k b' v') : IsClassOf P k (b + b') (v + v') := by
  obtain ⟨hb, rfl⟩ := h
  obtain ⟨hb', rfl⟩ := h'
  have hs : P.d k ((ComplexShape.down ℕ).next k) (b + b') = 0 := by
    rw [map_add, hb, hb', add_zero]
  exact ⟨hs, (ImplicitAtlas.Full.GA.Impl.ReliefStalk.chainClass_add P k b b' hb hb' hs).symm⟩

theorem isClassOf_smul (r : R) {b : P.X k} {v : P.homology k} (h : IsClassOf P k b v) :
    IsClassOf P k (r • b) (r • v) := by
  obtain ⟨hb, rfl⟩ := h
  have hs : P.d k ((ComplexShape.down ℕ).next k) (r • b) = 0 := by
    rw [map_smul, hb, smul_zero]
  exact ⟨hs, (ImplicitAtlas.Full.GA.Impl.ReliefStalk.chainClass_smul P k r b hb hs).symm⟩

end Class

section Cycles

variable {A : ImplicitAtlas.Full.GA.Atlas X ι d} {I : Finset ι} {R : Type} [CommRing R]
  {K K' : KSet (A.Regular I)}

theorem chain_map_d {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) (i j : ℕ)
    (x : P.X i) : Q.d i j (φ.f i x) = φ.f j (P.d i j x) :=
  ConcreteCategory.congr_hom (φ.comm i j) x

/-- Restriction of a relief cycle to a smaller compact set. -/
def reliefRestrict (h : K'.1 ⊆ K.1) (c : ReliefCycle A I R K) : ReliefCycle A I R K' where
  bdChain := (ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K)ᶜ (reliefBdSet A I K')ᶜ
    (ContinuousMap.id _) (fun _ hy hy' => hy (h hy'))).f (regDim A I - 1) c.bdChain
  chain := (ImplicitAtlas.Full.HA.pairMap R K.1ᶜ K'.1ᶜ (ContinuousMap.id _)
    (fun _ hy hy' => hy (h hy'))).f (regDim A I) c.chain
  bd_closed := by
    rw [chain_map_d, c.bd_closed, map_zero]
  boundary_eq := by
    have sq : ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K)ᶜ (reliefBdSet A I K')ᶜ
          (ContinuousMap.id _) (fun _ hy hy' => hy (h hy')) ≫
        ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K')ᶜ K'.1ᶜ (bdSetIncl A I)
          (fun _ hy => hy) =
        ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I)
          (fun _ hy => hy) ≫
        ImplicitAtlas.Full.HA.pairMap R K.1ᶜ K'.1ᶜ (ContinuousMap.id _)
          (fun _ hy hy' => hy (h hy')) := by
      rw [ImplicitAtlas.Full.HA.pairMap_comp, ImplicitAtlas.Full.HA.pairMap_comp]
      rfl
    have sq' := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
    rw [chain_map_d, c.boundary_eq, map_neg]
    exact congrArg Neg.neg sq'.symm

theorem pointChain_restrict (h : K'.1 ⊆ K.1) (c : ReliefCycle A I R K) (z : A.Regular I)
    (hz : z ∈ K'.1) : (reliefRestrict h c).pointChain z hz = c.pointChain z (h hz) := by
  have sq : ImplicitAtlas.Full.HA.pairMap R K.1ᶜ K'.1ᶜ (ContinuousMap.id _)
        (fun _ hy hy' => hy (h hy')) ≫
      ImplicitAtlas.Full.HA.pairMap R K'.1ᶜ ({z}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
        (mapsTo_compl_singleton z hz) =
      ImplicitAtlas.Full.HA.pairMap R K.1ᶜ ({z}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
        (mapsTo_compl_singleton z (h hz)) := by
    rw [ImplicitAtlas.Full.HA.pairMap_comp]
    rfl
  have sq' := ConcreteCategory.congr_hom (congrArg (fun f => f.f (regDim A I)) sq) c.chain
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
  exact sq'

theorem pointBdChain_restrict (h : K'.1 ⊆ K.1) (c : ReliefCycle A I R K) (z : A.Regular I)
    (hzbd : z.val ∈ A.charts.bd I) (hz : z ∈ K'.1) :
    (reliefRestrict h c).pointBdChain z hzbd hz = c.pointBdChain z hzbd (h hz) := by
  have sq : ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K)ᶜ (reliefBdSet A I K')ᶜ
        (ContinuousMap.id _) (fun _ hy hy' => hy (h hy')) ≫
      ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K')ᶜ
        ({⟨z, hzbd⟩} : Set (BoundaryRegular A I))ᶜ (bdSetIdent A I)
        (mapsTo_bd_singleton z hzbd hz) =
      ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K)ᶜ
        ({⟨z, hzbd⟩} : Set (BoundaryRegular A I))ᶜ (bdSetIdent A I)
        (mapsTo_bd_singleton z hzbd (h hz)) := by
    rw [ImplicitAtlas.Full.HA.pairMap_comp]
    rfl
  have sq' := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
  exact sq'

theorem represents_restrict (h : K'.1 ⊆ K.1) {c : ReliefCycle A I R K} {z : A.Regular I}
    (hz : z ∈ K'.1) {v : chartLine A I z R} (hc : c.Represents z (h hz) v) :
    (reliefRestrict h c).Represents z hz v := by
  unfold ReliefCycle.Represents at hc ⊢
  split_ifs at hc ⊢ with hb
  · rw [pointBdChain_restrict]
    exact hc
  · rw [pointChain_restrict]
    exact hc

/-- The zero relief cycle. -/
def reliefZero (A : ImplicitAtlas.Full.GA.Atlas X ι d) (I : Finset ι) (R : Type) [CommRing R]
    (K : KSet (A.Regular I)) : ReliefCycle A I R K where
  bdChain := 0
  chain := 0
  bd_closed := map_zero _
  boundary_eq := by rw [map_zero, map_zero, neg_zero]

/-- Sum of relief cycles. -/
def reliefAdd (c c' : ReliefCycle A I R K) : ReliefCycle A I R K where
  bdChain := c.bdChain + c'.bdChain
  chain := c.chain + c'.chain
  bd_closed := by rw [map_add, c.bd_closed, c'.bd_closed, add_zero]
  boundary_eq := by rw [map_add, map_add, c.boundary_eq, c'.boundary_eq, neg_add]

/-- Scalar multiple of a relief cycle. -/
def reliefSmul (r : R) (c : ReliefCycle A I R K) : ReliefCycle A I R K where
  bdChain := r • c.bdChain
  chain := r • c.chain
  bd_closed := by rw [map_smul, c.bd_closed, smul_zero]
  boundary_eq := by rw [map_smul, map_smul, c.boundary_eq, smul_neg]

theorem represents_zero (z : A.Regular I) (hz : z ∈ K.1) :
    (reliefZero A I R K).Represents z hz 0 := by
  unfold ReliefCycle.Represents
  split_ifs with hb
  · have e1 : (reliefZero A I R K).pointBdChain z hb hz = 0 := by
      unfold ReliefCycle.pointBdChain reliefZero
      exact map_zero _
    rw [e1, map_zero]
    exact isClassOf_zero _ _
  · have e1 : (reliefZero A I R K).pointChain z hz = 0 := by
      unfold ReliefCycle.pointChain reliefZero
      exact map_zero _
    rw [e1, map_zero]
    exact isClassOf_zero _ _

theorem represents_add {c c' : ReliefCycle A I R K} {z : A.Regular I} {hz : z ∈ K.1}
    {v v' : chartLine A I z R} (hc : c.Represents z hz v) (hc' : c'.Represents z hz v') :
    (reliefAdd c c').Represents z hz (v + v') := by
  unfold ReliefCycle.Represents at hc hc' ⊢
  split_ifs at hc hc' ⊢ with hb
  · have e1 : (reliefAdd c c').pointBdChain z hb hz =
        c.pointBdChain z hb hz + c'.pointBdChain z hb hz := by
      unfold ReliefCycle.pointBdChain reliefAdd
      exact map_add _ _ _
    rw [e1, map_add]
    exact isClassOf_add _ _ hc hc'
  · have e1 : (reliefAdd c c').pointChain z hz = c.pointChain z hz + c'.pointChain z hz := by
      unfold ReliefCycle.pointChain reliefAdd
      exact map_add _ _ _
    rw [e1, map_add]
    exact isClassOf_add _ _ hc hc'

theorem represents_smul (r : R) {c : ReliefCycle A I R K} {z : A.Regular I} {hz : z ∈ K.1}
    {v : chartLine A I z R} (hc : c.Represents z hz v) :
    (reliefSmul r c).Represents z hz (r • v) := by
  unfold ReliefCycle.Represents at hc ⊢
  split_ifs at hc ⊢ with hb
  · have e1 : (reliefSmul r c).pointBdChain z hb hz = r • c.pointBdChain z hb hz := by
      unfold ReliefCycle.pointBdChain reliefSmul
      exact map_smul _ _ _
    rw [e1, map_smul]
    exact isClassOf_smul _ _ r hc
  · have e1 : (reliefSmul r c).pointChain z hz = r • c.pointChain z hz := by
      unfold ReliefCycle.pointChain reliefSmul
      exact map_smul _ _ _
    rw [e1, map_smul]
    exact isClassOf_smul _ _ r hc

/-! ## The sections of the right sheaf form a module -/

theorem isRegularSection_mono {S S' : Set (RegularZero A I)} (h : S' ⊆ S)
    {t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R}
    (ht : IsRegularSection A I R S t) :
    IsRegularSection A I R S' (fun z => t ⟨z.1, h z.2⟩) := by
  intro z₀
  obtain ⟨K, hK, hc⟩ := ht ⟨z₀.1, h z₀.2⟩
  refine ⟨K, hK, fun w => ?_⟩
  obtain ⟨c, hc'⟩ := hc w
  exact ⟨c, fun z hz => hc' ⟨z.1, h z.2⟩ hz⟩

theorem isRegularSection_zero (S : Set (RegularZero A I)) :
    IsRegularSection A I R S (fun _ => 0) := by
  intro z₀
  obtain ⟨K, hK⟩ := exists_compact_nhd A I z₀.1.chart
  refine ⟨K, hK, fun w => ⟨reliefZero A I R K, fun z hz => ?_⟩⟩
  exact represents_zero z.1.chart hz

theorem isRegularSection_add {S : Set (RegularZero A I)}
    {t t' : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R}
    (ht : IsRegularSection A I R S t) (ht' : IsRegularSection A I R S t') :
    IsRegularSection A I R S (fun z => t z + t' z) := by
  intro z₀
  obtain ⟨K, hK, hc⟩ := ht z₀
  obtain ⟨K', hK', hc'⟩ := ht' z₀
  haveI := A.charts.hausdorff I
  have hKK : IsCompact (K.1 ∩ K'.1) := K.2.inter_right K'.2.isClosed
  refine ⟨⟨K.1 ∩ K'.1, hKK⟩, by rw [interior_inter]; exact ⟨hK, hK'⟩, fun w => ?_⟩
  obtain ⟨c, h1⟩ := hc w
  obtain ⟨c', h2⟩ := hc' w
  have hl : (⟨K.1 ∩ K'.1, hKK⟩ : KSet (A.Regular I)).1 ⊆ K.1 := Set.inter_subset_left
  have hr : (⟨K.1 ∩ K'.1, hKK⟩ : KSet (A.Regular I)).1 ⊆ K'.1 := Set.inter_subset_right
  refine ⟨reliefAdd (reliefRestrict hl c) (reliefRestrict hr c'), fun z hz => ?_⟩
  exact represents_add (represents_restrict hl hz (h1 z (hl hz)))
    (represents_restrict hr hz (h2 z (hr hz)))

theorem isRegularSection_smul (r : R) {S : Set (RegularZero A I)}
    {t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R}
    (ht : IsRegularSection A I R S t) :
    IsRegularSection A I R S (fun z => r • t z) := by
  intro z₀
  obtain ⟨K, hK, hc⟩ := ht z₀
  refine ⟨K, hK, fun w => ?_⟩
  obtain ⟨c, h1⟩ := hc w
  exact ⟨reliefSmul r c, fun z hz => represents_smul r (h1 z hz)⟩

end Cycles

/-! ## The descent presheaf -/

section Presheaf

variable (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
  {u : NormalComparisonLaws A R} (F : OrientationFibreData A R u)

/-- The part of the regular zero set of the chart `I` lying over `V`. -/
def overSet (I : Finset ι) (V : Opens X) : Set (RegularZero A I) := {z | z.base ∈ V}

/-- The components in the chart `I` of a family of fibre elements over `V`. -/
def chartFamily (V : Opens X) (σ : ∀ x : V, F.fibre x.1) (I : Finset ι) :
    ∀ z : overSet A I V, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R :=
  fun z => F.identify I z.1.base z.1.chart z.1.foot (σ ⟨z.1.base, z.2⟩)

/-- The families of fibre elements over `V` which are regular in every chart. -/
def compatibleFamilies (V : Opens X) : Submodule R (∀ x : V, F.fibre x.1) where
  carrier := {σ | ∀ I : Finset ι,
    IsRegularSection A I R (overSet A I V) (chartFamily A R F V σ I)}
  zero_mem' := by
    intro I
    have e : chartFamily A R F V 0 I = fun _ => 0 :=
      funext fun z => map_zero (F.identify I z.1.base z.1.chart z.1.foot)
    rw [e]
    exact isRegularSection_zero _
  add_mem' := by
    intro σ τ hσ hτ I
    have e : chartFamily A R F V (σ + τ) I =
        fun z => chartFamily A R F V σ I z + chartFamily A R F V τ I z :=
      funext fun z => map_add (F.identify I z.1.base z.1.chart z.1.foot) _ _
    rw [e]
    exact isRegularSection_add (hσ I) (hτ I)
  smul_mem' := by
    intro r σ hσ I
    have e : chartFamily A R F V (r • σ) I = fun z => r • chartFamily A R F V σ I z :=
      funext fun z => map_smul (F.identify I z.1.base z.1.chart z.1.foot) r _
    rw [e]
    exact isRegularSection_smul r (hσ I)

theorem mem_compatibleFamilies (V : Opens X) (σ : ∀ x : V, F.fibre x.1) :
    σ ∈ compatibleFamilies A R F V ↔ ∀ I : Finset ι,
      IsRegularSection A I R (overSet A I V) (chartFamily A R F V σ I) :=
  Iff.rfl

/-- Restriction of compatible families. -/
def familyRes {V W : Opens X} (h : W ≤ V) :
    compatibleFamilies A R F V →ₗ[R] compatibleFamilies A R F W where
  toFun σ := ⟨fun x => σ.1 ⟨x.1, h x.2⟩, fun I =>
    isRegularSection_mono (S := overSet A I V) (S' := overSet A I W) (fun _ hz => h hz) (σ.2 I)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem familyRes_apply {V W : Opens X} (h : W ≤ V) (σ : compatibleFamilies A R F V) (x : W) :
    (familyRes A R F h σ).1 x = σ.1 ⟨x.1, h x.2⟩ := rfl

end Presheaf

set_option linter.unusedVariables false in
/-- The presheaf of compatible local families: the descent presheaf of the virtual orientation
sheaf `o_{X,A}` of Definition 4.1.3.  The hypotheses beyond the fibre data are not used by the
presheaf itself; they are the common parameters of the gluing construction. -/
def gluedOpen (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
    (hO : ImplicitAtlas.Full.GA.LocallyOrientable A)
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) : ImplicitAtlas.Full.HA.OpenModule R X where
  obj V := ModuleCat.of R (compatibleFamilies A R F V)
  res _ _ h := ModuleCat.ofHom (familyRes A R F h)
  res_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro σ
    rfl
  res_comp _ _ _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro σ
    rfl

section Interface

variable (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
  (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
  (hO : ImplicitAtlas.Full.GA.LocallyOrientable A)
  (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
  (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
  (F : OrientationFibreData A R u)

theorem gluedOpen_obj (V : Opens X) :
    (gluedOpen A R hU hO hm hlines u hF F).obj V =
      ModuleCat.of R (compatibleFamilies A R F V) := rfl

theorem gluedOpen_res {V W : Opens X} (h : W ≤ V) :
    (gluedOpen A R hU hO hm hlines u hF F).res V W h = ModuleCat.ofHom (familyRes A R F h) := rfl

/-- The value of a section at a point of its domain. -/
def gluedValue (V : Opens X) (x : X) (hx : x ∈ V) :
    (gluedOpen A R hU hO hm hlines u hF F).obj V →ₗ[R] F.fibre x :=
  (LinearMap.proj (R := R) (φ := fun y : V => F.fibre y.1) ⟨x, hx⟩).comp
    (compatibleFamilies A R F V).subtype

theorem gluedValue_res {V W : Opens X} (h : W ≤ V) (x : X) (hx : x ∈ W)
    (a : (gluedOpen A R hU hO hm hlines u hF F).obj V) :
    gluedValue A R hU hO hm hlines u hF F W x hx
        ((gluedOpen A R hU hO hm hlines u hF F).res V W h a) =
      gluedValue A R hU hO hm hlines u hF F V x (h hx) a := rfl

/-- Sections are determined by their values. -/
theorem gluedValue_ext (V : Opens X) (a b : (gluedOpen A R hU hO hm hlines u hF F).obj V)
    (h : ∀ (x : X) (hx : x ∈ V), gluedValue A R hU hO hm hlines u hF F V x hx a =
      gluedValue A R hU hO hm hlines u hF F V x hx b) : a = b :=
  Subtype.ext (funext fun x => h x.1 x.2)

end Interface

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame

end

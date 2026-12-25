import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ChartTransport

/-!
# Local frames of the descent presheaf of the virtual orientation sheaf (Pardon Def. 4.1.3, A.6)

Near every point `x` of `X` there is a section `σ0` of `gluedOpen` which generates every fibre
and such that, for every smaller open `V`, a family `y ↦ f y • σ0 y` is compatible exactly when
`f` is locally constant (`exists_glued_frame`).

The section is `identify⁻¹ τ` for a local frame `τ` of one regular chart which is invariant
under the stabilizer of the chosen chart point.  Its regularity in an arbitrary chart `J` is
obtained through the chart `I ∪ J` from the two normal extensions.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection

open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]

/-! ## Elementary facts on the action and the footprints -/

theorem act_inv_cancel (I : Finset ι) (g : Gamma A.lab I) (y : A.Regular I) :
    A.regularAct I g (A.regularAct I g⁻¹ y) = y := by
  rw [regularAct_mul, mul_inv_cancel, regularAct_one]

theorem inv_act_cancel (I : Finset ι) (g : Gamma A.lab I) (y : A.Regular I) :
    A.regularAct I g⁻¹ (A.regularAct I g y) = y := by
  rw [regularAct_mul, inv_mul_cancel, regularAct_one]

theorem obs_act_inv (I : Finset ι) (g : Gamma A.lab I) (w : ObsLine A.lab I R) :
    (obsLineAction (R := R) A.lab I g).hom ((obsLineAction (R := R) A.lab I g⁻¹).hom w) = w := by
  have h := obsLineAction_mul (R := R) A.lab I g g⁻¹
  rw [mul_inv_cancel, obsLineAction_one] at h
  exact (ConcreteCategory.congr_hom h w).symm

theorem foot_mem (I : Finset ι) {y : A.charts.space I} {x : X}
    (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y (A.base x)) : A.base x ∈ A.charts.foot ∅ I := by
  obtain ⟨h, z, hz⟩ := p
  rw [← hz]
  exact (A.transitions.psi ∅ I h ⟨y, z⟩).property

theorem act_over (I : Finset ι) (x : X) (y y' : A.Regular I)
    (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x))
    (p' : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y'.val (A.base x)) :
    ∃ g : Gamma A.lab I, A.regularAct I g y = y' := by
  obtain ⟨h, z, hz⟩ := p
  obtain ⟨h', z', hz'⟩ := p'
  obtain ⟨g, _, hg⟩ := (A.transitions.orbit ∅ I h ⟨y.val, z⟩ ⟨y'.val, z'⟩).1
    (Subtype.ext (hz.trans hz'.symm))
  exact ⟨g, Subtype.ext hg⟩

theorem regular_of_foot (I : Finset ι) (x : X) (y : A.Regular I)
    (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x)) (z : A.charts.space I)
    (q : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I z (A.base x)) : z ∈ A.charts.reg I := by
  obtain ⟨h, a, ha⟩ := p
  obtain ⟨h', b, hb⟩ := q
  obtain ⟨g, _, hg⟩ := (A.transitions.orbit ∅ I h ⟨y.val, a⟩ ⟨z, b⟩).1
    (Subtype.ext (ha.trans hb.symm))
  have e : A.charts.act I g y.val = z := hg
  rw [← e]
  exact A.charts.reg_act I g _ y.property

/-- Near a regular zero of a chart all regular zeros lie over a given open neighbourhood of its
base point. -/
theorem exists_nbhd_base (J : Finset ι) (z0 : RegularZero A J) (V : Set X) (hV : IsOpen V)
    (h : z0.base ∈ V) : ∃ N : Set (A.Regular J), IsOpen N ∧ z0.chart ∈ N ∧
      ∀ z : RegularZero A J, z.chart ∈ N → z.base ∈ V := by
  have ho : IsOpen ((fun w => (RegularZero.graphHomeomorph A J w).base) ⁻¹' V) :=
    hV.preimage ((RegularZero.pr₁ A J).continuous.comp
      (RegularZero.graphHomeomorph A J).continuous)
  obtain ⟨O1, hO1, e1⟩ := isOpen_induced_iff.mp ho
  obtain ⟨O2, hO2, e2⟩ := isOpen_induced_iff.mp hO1
  have key : ∀ z : RegularZero A J, z.chart.val ∈ O2 ↔ z.base ∈ V := by
    intro z
    have this : (RegularZero.graphHomeomorph A J).symm z ∈
        (fun w => (RegularZero.graphHomeomorph A J w).base) ⁻¹' V ↔ z.base ∈ V := by
      show (RegularZero.graphHomeomorph A J ((RegularZero.graphHomeomorph A J).symm z)).base ∈ V ↔ _
      rw [(RegularZero.graphHomeomorph A J).apply_symm_apply]
    rw [← this, ← e1]
    show z.chart.val ∈ O2 ↔ ((RegularZero.graphHomeomorph A J).symm z).val ∈ O1
    rw [← e2]
    rfl
  exact ⟨Subtype.val ⁻¹' O2, hO2.preimage continuous_subtype_val, (key z0).mpr h,
    fun z hz => (key z).mp hz⟩

/-! ## Pushing relief cycles along the group action -/

theorem eqToHom_hom_symm {M N : ModuleCat.{0} R} (h : M = N) (x : N) :
    (eqToHom h).hom ((eqToHom h.symm).hom x) = x := by
  subst h
  rfl

theorem isClassOf_map {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) (k : ℕ) {b : P.X k}
    {v : P.homology k} (h : IsClassOf P k b v) :
    IsClassOf Q k (φ.f k b) (HomologicalComplex.homologyMap φ k v) := by
  obtain ⟨hb, rfl⟩ := h
  have hs : Q.d k ((ComplexShape.down ℕ).next k) (φ.f k b) = 0 := by
    rw [chain_map_d, hb, map_zero]
  exact ⟨hs, ImplicitAtlas.Full.GA.Impl.ReliefStalk.chainClass_map P k φ b hb hs⟩

section Push

variable (I : Finset ι) (g : Gamma A.lab I)

/-- The translate of a compact set. -/
def pushK (K : KSet (A.Regular I)) : KSet (A.Regular I) :=
  ⟨regCont A I g '' K.1, K.2.image (regCont A I g).continuous⟩

theorem mapsTo_push (K : KSet (A.Regular I)) :
    Set.MapsTo (regCont A I g) K.1ᶜ (pushK A I g K).1ᶜ := by
  rintro y hy ⟨z, hz, e⟩
  exact hy (regCont_injective A I g e ▸ hz)

theorem mapsTo_push_bd (K : KSet (A.Regular I)) :
    Set.MapsTo (bdCont A I g) (reliefBdSet A I K)ᶜ (reliefBdSet A I (pushK A I g K))ᶜ := by
  intro y hy h
  obtain ⟨z, hz, e⟩ := h
  have e' : z = y.1 := regCont_injective A I g e
  exact hy (show y.1 ∈ K.1 from e' ▸ hz)

/-- The push-forward of a relief cycle by the action of `g`. -/
def reliefPush {K : KSet (A.Regular I)} (c : ReliefCycle A I R K) :
    ReliefCycle A I R (pushK A I g K) where
  bdChain := (HA.pairMap R (reliefBdSet A I K)ᶜ (reliefBdSet A I (pushK A I g K))ᶜ
    (bdCont A I g) (mapsTo_push_bd A I g K)).f (regDim A I - 1) c.bdChain
  chain := (HA.pairMap R K.1ᶜ (pushK A I g K).1ᶜ (regCont A I g) (mapsTo_push A I g K)).f
    (regDim A I) c.chain
  bd_closed := by
    rw [chain_map_d, c.bd_closed, map_zero]
  boundary_eq := by
    have sq : HA.pairMap R (reliefBdSet A I K)ᶜ (reliefBdSet A I (pushK A I g K))ᶜ
          (bdCont A I g) (mapsTo_push_bd A I g K) ≫
        HA.pairMap R (reliefBdSet A I (pushK A I g K))ᶜ (pushK A I g K).1ᶜ (bdSetIncl A I)
          (fun _ hy => hy) =
        HA.pairMap R (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I) (fun _ hy => hy) ≫
        HA.pairMap R K.1ᶜ (pushK A I g K).1ᶜ (regCont A I g) (mapsTo_push A I g K) := by
      rw [HA.pairMap_comp, HA.pairMap_comp]
      rfl
    have sq' := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
    rw [chain_map_d, c.boundary_eq, map_neg]
    exact congrArg Neg.neg sq'.symm

theorem pointChain_push {K : KSet (A.Regular I)} (c : ReliefCycle A I R K) (z : A.Regular I)
    (hz : z ∈ K.1) (hz' : A.regularAct I g z ∈ (pushK A I g K).1) :
    (reliefPush A R I g c).pointChain (A.regularAct I g z) hz' =
      (HA.pairMap R ({z}ᶜ : Set (A.Regular I)) ({A.regularAct I g z}ᶜ : Set (A.Regular I))
        (regCont A I g) (regCont_mapsTo_any A I z g)).f (regDim A I) (c.pointChain z hz) := by
  have sq : HA.pairMap R K.1ᶜ (pushK A I g K).1ᶜ (regCont A I g) (mapsTo_push A I g K) ≫
      HA.pairMap R (pushK A I g K).1ᶜ ({A.regularAct I g z}ᶜ : Set (A.Regular I))
        (ContinuousMap.id _) (mapsTo_compl_singleton (A.regularAct I g z) hz') =
      HA.pairMap R K.1ᶜ ({z}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
        (mapsTo_compl_singleton z hz) ≫
      HA.pairMap R ({z}ᶜ : Set (A.Regular I)) ({A.regularAct I g z}ᶜ : Set (A.Regular I))
        (regCont A I g) (regCont_mapsTo_any A I z g) := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  have sq' := ConcreteCategory.congr_hom (congrArg (fun f => f.f (regDim A I)) sq) c.chain
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
  exact sq'

theorem pointBdChain_push {K : KSet (A.Regular I)} (c : ReliefCycle A I R K) (z : A.Regular I)
    (hzbd : z.val ∈ A.charts.bd I) (hz : z ∈ K.1)
    (hzbd' : (A.regularAct I g z).val ∈ A.charts.bd I)
    (hz' : A.regularAct I g z ∈ (pushK A I g K).1) :
    (reliefPush A R I g c).pointBdChain (A.regularAct I g z) hzbd' hz' =
      (HA.pairMap R ({(⟨z, hzbd⟩ : BoundaryRegular A I)}ᶜ : Set (BoundaryRegular A I))
        ({(⟨A.regularAct I g z, hzbd'⟩ : BoundaryRegular A I)}ᶜ : Set (BoundaryRegular A I))
        (bdCont A I g) (bdCont_mapsTo_any A I z hzbd g)).f (regDim A I - 1)
        (c.pointBdChain z hzbd hz) := by
  have sq : HA.pairMap R (reliefBdSet A I K)ᶜ (reliefBdSet A I (pushK A I g K))ᶜ
        (bdCont A I g) (mapsTo_push_bd A I g K) ≫
      HA.pairMap R (reliefBdSet A I (pushK A I g K))ᶜ
        ({(⟨A.regularAct I g z, hzbd'⟩ : BoundaryRegular A I)}ᶜ : Set (BoundaryRegular A I))
        (bdSetIdent A I) (mapsTo_bd_singleton (A.regularAct I g z) hzbd' hz') =
      HA.pairMap R (reliefBdSet A I K)ᶜ
        ({(⟨z, hzbd⟩ : BoundaryRegular A I)}ᶜ : Set (BoundaryRegular A I))
        (bdSetIdent A I) (mapsTo_bd_singleton z hzbd hz) ≫
      HA.pairMap R ({(⟨z, hzbd⟩ : BoundaryRegular A I)}ᶜ : Set (BoundaryRegular A I))
        ({(⟨A.regularAct I g z, hzbd'⟩ : BoundaryRegular A I)}ᶜ : Set (BoundaryRegular A I))
        (bdCont A I g) (bdCont_mapsTo_any A I z hzbd g) := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  have sq' := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
  exact sq'

/-- The pushed cycle represents the transported value. -/
theorem represents_push {K : KSet (A.Regular I)} {c : ReliefCycle A I R K} {z : A.Regular I}
    {hz : z ∈ K.1} {v : chartLine A I z R} (h : c.Represents z hz v) (y' : A.Regular I)
    (hy' : A.regularAct I g z = y') (hz' : y' ∈ (pushK A I g K).1) :
    (reliefPush A R I g c).Represents y' hz' ((chartMap A R I g z y' hy').hom v) := by
  subst hy'
  unfold ReliefCycle.Represents at h ⊢
  by_cases hb : z.val ∈ A.charts.bd I
  · have hb' : (A.regularAct I g z).val ∈ A.charts.bd I :=
      (regularAct_mem_bd_iff A I z g).mpr hb
    rw [dif_pos hb] at h
    rw [dif_pos hb', pointBdChain_push A R I g c z hb hz hb' hz']
    have e : (eqToHom (chartLine_of_bd A I (A.regularAct I g z) hb' R)).hom
          ((chartMap A R I g z _ rfl).hom v) =
        HomologicalComplex.homologyMap
          (HA.pairMap R ({(⟨z, hb⟩ : BoundaryRegular A I)}ᶜ : Set (BoundaryRegular A I))
            ({(⟨A.regularAct I g z, hb'⟩ : BoundaryRegular A I)}ᶜ : Set (BoundaryRegular A I))
            (bdCont A I g) (bdCont_mapsTo_any A I z hb g)) (regDim A I - 1)
          ((eqToHom (chartLine_of_bd A I z hb R)).hom v) := by
      unfold chartMap boundaryMap
      rw [dif_pos hb]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact eqToHom_hom_symm R _ _
    rw [e]
    exact isClassOf_map R _ _ h
  · have hb' : (A.regularAct I g z).val ∉ A.charts.bd I :=
      (regularAct_mem_bd_iff A I z g).not.mpr hb
    rw [dif_neg hb] at h
    rw [dif_neg hb', pointChain_push A R I g c z hz hz']
    have e : (eqToHom (chartLine_of_not_bd A I (A.regularAct I g z) hb' R)).hom
          ((chartMap A R I g z _ rfl).hom v) =
        HomologicalComplex.homologyMap
          (HA.pairMap R ({z}ᶜ : Set (A.Regular I))
            ({A.regularAct I g z}ᶜ : Set (A.Regular I))
            (regCont A I g) (regCont_mapsTo_any A I z g)) (regDim A I)
          ((eqToHom (chartLine_of_not_bd A I z hb R)).hom v) := by
      unfold chartMap interiorMap
      rw [dif_neg hb]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact eqToHom_hom_symm R _ _
    rw [e]
    exact isClassOf_map R _ _ h

/-- The regular zero `g⁻¹ z`. -/
def invPt (z : RegularZero A I) : RegularZero A I :=
  ⟨z.base, A.regularAct I g⁻¹ z.chart, footTransport A I z.chart z.base z.foot g⁻¹⟩

/-- The translate of a family by `g`. -/
def transFam (S : Set (RegularZero A I))
    (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R) :
    ∀ z : {z : RegularZero A I | invPt A I g z ∈ S},
      ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R :=
  fun z => (chartMap A R I g (A.regularAct I g⁻¹ z.1.chart) z.1.chart
      (act_inv_cancel A I g z.1.chart)).hom ∘ₗ t ⟨invPt A I g z.1, z.2⟩ ∘ₗ
    (obsLineAction (R := R) A.lab I g⁻¹).hom

/-- Translates of regular sections are regular. -/
theorem isRegularSection_trans (S : Set (RegularZero A I))
    (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (ht : IsRegularSection A I R S t) :
    IsRegularSection A I R {z : RegularZero A I | invPt A I g z ∈ S} (transFam A R I g S t) := by
  intro z0
  obtain ⟨K, hK, hc⟩ := ht ⟨invPt A I g z0.1, z0.2⟩
  have hopen : IsOpen (regCont A I g⁻¹ ⁻¹' interior K.1) :=
    isOpen_interior.preimage (regCont A I g⁻¹).continuous
  have hsub : regCont A I g⁻¹ ⁻¹' interior K.1 ⊆ (pushK A I g K).1 := fun y hy =>
    ⟨A.regularAct I g⁻¹ y, interior_subset hy, act_inv_cancel A I g y⟩
  refine ⟨pushK A I g K, interior_maximal hsub hopen hK, fun w => ?_⟩
  obtain ⟨c, h1⟩ := hc ((obsLineAction (R := R) A.lab I g⁻¹).hom w)
  refine ⟨reliefPush A R I g c, fun z hz => ?_⟩
  have hz' : A.regularAct I g⁻¹ z.1.chart ∈ K.1 := by
    obtain ⟨y, hy, e⟩ := hz
    have this : y = A.regularAct I g⁻¹ z.1.chart :=
      regCont_injective A I g (e.trans (act_inv_cancel A I g z.1.chart).symm)
    exact this ▸ hy
  exact represents_push A R I g (h1 ⟨invPt A I g z.1, z.2⟩ hz') _ _ hz

end Push

/-- A family which is locally a constant multiple of regular sections is regular. -/
theorem isRegularSection_of_eq_smul (I : Finset ι) (S : Set (RegularZero A I))
    (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (h : ∀ z0 : S, ∃ N : Set (A.Regular I), IsOpen N ∧ z0.1.chart ∈ N ∧
      ∃ (S' : Set (RegularZero A I))
        (t' : ∀ z : S', ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R),
        IsRegularSection A I R S' t' ∧ ∃ r : R, ∀ z : S, z.1.chart ∈ N →
          ∃ hz : z.1 ∈ S', t z = r • t' ⟨z.1, hz⟩) :
    IsRegularSection A I R S t := by
  intro z0
  obtain ⟨N, hN, hz0N, S', t', ht', r, hr⟩ := h z0
  obtain ⟨hz0', _⟩ := hr z0 hz0N
  obtain ⟨K, hK, hc⟩ := ht' ⟨z0.1, hz0'⟩
  obtain ⟨K', hK'c, hK'i, hK'⟩ := exists_compact_nhd_in A I z0.1.chart (interior K.1 ∩ N)
    (isOpen_interior.inter hN) ⟨hK, hz0N⟩
  have hsub : K' ⊆ K.1 := fun y hy => interior_subset (hK' hy).1
  refine ⟨⟨K', hK'c⟩, hK'i, fun w => ?_⟩
  obtain ⟨c, h1⟩ := hc w
  refine ⟨reliefSmul r (reliefRestrict (K := K) (K' := ⟨K', hK'c⟩) hsub c), fun z hz => ?_⟩
  obtain ⟨hz', e⟩ := hr z (hK' hz).2
  rw [e]
  exact represents_smul r
    (represents_restrict (K' := ⟨K', hK'c⟩) hsub hz (h1 ⟨z.1, hz'⟩ (hsub hz)))

/-! ## The fibre data -/

section Fibre

variable {u : NormalComparisonLaws A R} (F : OrientationFibreData A R u)

theorem identify_chartMap (I : Finset ι) (g : Gamma A.lab I) (x : X) (y y' : A.Regular I)
    (h : A.regularAct I g y = y') (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x))
    (p' : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y'.val (A.base x)) (v : F.fibre x) :
    F.identify I x y' p' v = (chartMap A R I g y y' h).hom ∘ₗ F.identify I x y p v ∘ₗ
      (obsLineAction (R := R) A.lab I g⁻¹).hom := by
  subst h
  refine LinearMap.ext fun w => ?_
  have k := F.transport I x y p g p' v ((obsLineAction (R := R) A.lab I g⁻¹).hom w)
  rw [obs_act_inv] at k
  rw [k, chartTransport_eq_chartMap]
  rfl

theorem identify_eq_normalExtension (I K : Finset ι) (h : I ⊆ K) (y : A.Regular I)
    (z : A.Regular K) (x : X) (pI : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x))
    (p : ImplicitAtlas.Full.GA.Foot A.transitions I K z.val y.val) (pK : ImplicitAtlas.Full.GA.Foot A.transitions ∅ K z.val (A.base x))
    (c : NormalModel A I K y z) (v : F.fibre x) :
    F.identify K x z pK v = normalExtension A R u.toNormalProductLaws I K h y z p c
      (F.identify I x y pI v) := by
  have sq := F.square I K h y z x pI p c v
  rw [sq]
  exact ((LinearEquiv.ofBijective _ (u.extension_bijective I K h y z p c)).apply_symm_apply _).symm

end Fibre

/-! ## A frame invariant under the stabilizer -/

theorem exists_equivariant_frame (hlines : LocalOrientationLineFacts A R) (I : Finset ι)
    (y0 : A.Regular I) (x0 : X) (p0 : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y0.val (A.base x0)) :
    ∃ W : Set (A.Regular I), IsOpen W ∧ y0 ∈ W ∧
      ∃ τ : ∀ y : A.Regular I, y ∈ W → (ObsLine A.lab I R →ₗ[R] chartLine A I y R),
        (∀ y (hy : y ∈ W), Function.Bijective (fun r : R => r • τ y hy)) ∧
        IsRegularSection A I R {z : RegularZero A I | z.chart ∈ W} (fun z => τ z.1.chart z.2) ∧
        (∀ (S : Set (RegularZero A I))
          (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R),
          IsRegularSection A I R S t → ∀ z0 : S, z0.1.chart ∈ W →
            ∃ N : Set (A.Regular I), IsOpen N ∧ z0.1.chart ∈ N ∧
              ∃ r : R, ∀ z : S, z.1.chart ∈ N → ∀ hz : z.1.chart ∈ W,
                t z = r • τ z.1.chart hz) ∧
        ∀ (g : Gamma A.lab I) (y y' : A.Regular I) (hy : y ∈ W) (hy' : y' ∈ W)
          (h : A.regularAct I g y = y') (x' : X), ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y'.val (A.base x') →
          τ y' hy' = (chartMap A R I g y y' h).hom ∘ₗ τ y hy ∘ₗ
            (obsLineAction (R := R) A.lab I g⁻¹).hom := by
  obtain ⟨W, hWo, hy0W, τ, hfree, hreg, huniq⟩ := exists_local_frame A R hlines I y0
  have hstab : ∀ g : Gamma A.lab I, A.regularAct I g y0 = y0 →
      ∃ N : Set (A.Regular I), IsOpen N ∧ y0 ∈ N ∧ ∀ z : RegularZero A I, z.chart ∈ N →
        ∀ (h1 : z.chart ∈ W) (h2 : A.regularAct I g⁻¹ z.chart ∈ W),
          (chartMap A R I g (A.regularAct I g⁻¹ z.chart) z.chart
              (act_inv_cancel A I g z.chart)).hom ∘ₗ τ _ h2 ∘ₗ
            (obsLineAction (R := R) A.lab I g⁻¹).hom = τ z.chart h1 := by
    intro g hg
    have hg' : A.regularAct I g⁻¹ y0 = y0 := by
      have k := inv_act_cancel A I g y0
      rwa [hg] at k
    have hT := isRegularSection_trans A R I g {z : RegularZero A I | z.chart ∈ W}
      (fun z => τ z.1.chart z.2) hreg
    let z0 : RegularZero A I := ⟨x0, y0, p0⟩
    have hz0 : invPt A I g z0 ∈ {z : RegularZero A I | z.chart ∈ W} := by
      show A.regularAct I g⁻¹ y0 ∈ W
      rw [hg']
      exact hy0W
    obtain ⟨N, hN, hz0N, r, hr⟩ := huniq _ _ hT ⟨z0, hz0⟩ hy0W
    have at0 : transFam A R I g {z : RegularZero A I | z.chart ∈ W}
        (fun z => τ z.1.chart z.2) ⟨z0, hz0⟩ = τ y0 hy0W := by
      have aux : ∀ (y : A.Regular I) (_ : y = y0) (hy : y ∈ W) (h : A.regularAct I g y = y0),
          (chartMap A R I g y y0 h).hom ∘ₗ τ y hy =
            (chartMap A R I g y0 y0 hg).hom ∘ₗ τ y0 hy0W := by
        intro y e hy h
        subst e
        rfl
      have hstabz : A.charts.act I g y0.val = y0.val := congrArg Subtype.val hg
      have hor := hlines.2.2.1 I y0 (p0.mem_extraZero A.transitions) g hstabz
        (ModuleCat.ofHom (τ y0 hy0W))
      have hor' : (chartMap A R I g y0 y0 hg).hom ∘ₗ τ y0 hy0W =
          τ y0 hy0W ∘ₗ (obsLineAction (R := R) A.lab I g).hom := by
        have e : chartMap A R I g y0 y0 hg = chartLineAction (R := R) A I y0 g hstabz :=
          (chartLineAction_eq_chartMap A R I g y0 hstabz).symm
        rw [e]
        exact (congrArg ModuleCat.Hom.hom hor).symm
      refine LinearMap.ext fun w => ?_
      have k := LinearMap.congr_fun ((aux _ hg' hz0 (act_inv_cancel A I g y0)).trans hor')
        ((obsLineAction (R := R) A.lab I g⁻¹).hom w)
      simp only [LinearMap.comp_apply] at k
      rw [obs_act_inv] at k
      exact k
    have hr1 : r = 1 := by
      have k := hr ⟨z0, hz0⟩ hz0N hy0W
      rw [at0] at k
      have this : (fun r : R => r • τ y0 hy0W) 1 = (fun r : R => r • τ y0 hy0W) r := by
        show (1 : R) • τ y0 hy0W = r • τ y0 hy0W
        rw [one_smul]
        exact k
      exact ((hfree y0 hy0W).injective this).symm
    refine ⟨N, hN, hz0N, fun z hzN h1 h2 => ?_⟩
    have k := hr ⟨z, h2⟩ hzN h1
    rw [hr1, one_smul] at k
    exact k
  haveI := A.charts.hausdorff I
  have hsep : ∀ g : Gamma A.lab I, ∃ M : Set (A.Regular I), IsOpen M ∧ y0 ∈ M ∧
      (A.regularAct I g y0 ≠ y0 → ∀ y ∈ M, A.regularAct I g y ∉ M) ∧
      (A.regularAct I g y0 = y0 → ∀ z : RegularZero A I, z.chart ∈ M →
        ∀ (h1 : z.chart ∈ W) (h2 : A.regularAct I g⁻¹ z.chart ∈ W),
          (chartMap A R I g (A.regularAct I g⁻¹ z.chart) z.chart
              (act_inv_cancel A I g z.chart)).hom ∘ₗ τ _ h2 ∘ₗ
            (obsLineAction (R := R) A.lab I g⁻¹).hom = τ z.chart h1) := by
    intro g
    by_cases hg : A.regularAct I g y0 = y0
    · obtain ⟨N, hN, hy, h⟩ := hstab g hg
      exact ⟨N, hN, hy, fun h' => absurd hg h', fun _ => h⟩
    · obtain ⟨O1, O2, h1, h2, m1, m2, hd⟩ := t2_separation (Ne.symm hg)
      refine ⟨O1 ∩ regCont A I g ⁻¹' O2, h1.inter (h2.preimage (regCont A I g).continuous),
        ⟨m1, m2⟩, fun _ y hy hgy => ?_, fun h => absurd h hg⟩
      exact Set.disjoint_left.mp hd hgy.1 hy.2
  choose M hMo hMy hMsep hMeq using hsep
  let Q : Set (A.Regular I) := W ∩ ⋂ g : Gamma A.lab I, M g
  have hQo : IsOpen Q := hWo.inter (isOpen_iInter_of_finite hMo)
  let W' : Set (A.Regular I) :=
    ⋂ g : {g : Gamma A.lab I // A.regularAct I g y0 = y0}, regCont A I g.1 ⁻¹' Q
  have hW'o : IsOpen W' :=
    isOpen_iInter_of_finite fun g => hQo.preimage (regCont A I g.1).continuous
  have hy0Q : y0 ∈ Q := ⟨hy0W, Set.mem_iInter.mpr hMy⟩
  have hy0W' : y0 ∈ W' := Set.mem_iInter.mpr fun g => by
    show A.regularAct I g.1 y0 ∈ Q
    rw [g.2]
    exact hy0Q
  have hW'Q : W' ⊆ Q := fun y hy => by
    have this := Set.mem_iInter.mp hy ⟨1, regularAct_one A I y0⟩
    change A.regularAct I 1 y ∈ Q at this
    rwa [regularAct_one] at this
  refine ⟨W', hW'o, hy0W', fun y hy => τ y (hW'Q hy).1, fun y hy => hfree y _, ?_, ?_, ?_⟩
  · exact isRegularSection_mono (S := {z : RegularZero A I | z.chart ∈ W})
      (S' := {z : RegularZero A I | z.chart ∈ W'}) (fun _ hz => (hW'Q hz).1) hreg
  · intro S t ht z0 hz0
    obtain ⟨N, hN, hz0N, r, hr⟩ := huniq S t ht z0 (hW'Q hz0).1
    exact ⟨N, hN, hz0N, r, fun z hz hzw => hr z hz (hW'Q hzw).1⟩
  · intro g y y' hy hy' h x' px'
    have hg : A.regularAct I g y0 = y0 := by
      by_contra hne
      have h1 : y ∈ M g := Set.mem_iInter.mp (hW'Q hy).2 g
      have h2 : y' ∈ M g := Set.mem_iInter.mp (hW'Q hy').2 g
      exact hMsep g hne y h1 (h.symm ▸ h2)
    have hy'M : y' ∈ M g := Set.mem_iInter.mp (hW'Q hy').2 g
    have hyinv : A.regularAct I g⁻¹ y' = y := by
      rw [← h]
      exact inv_act_cancel A I g y
    have hinvW : A.regularAct I g⁻¹ y' ∈ W := by
      rw [hyinv]
      exact (hW'Q hy).1
    have k := hMeq g hg ⟨x', y', px'⟩ hy'M (hW'Q hy').1 hinvW
    have aux : ∀ (w : A.Regular I) (_ : w = y) (hw : w ∈ W) (hh : A.regularAct I g w = y'),
        (chartMap A R I g w y' hh).hom ∘ₗ τ w hw ∘ₗ (obsLineAction (R := R) A.lab I g⁻¹).hom =
          (chartMap A R I g y y' h).hom ∘ₗ τ y (hW'Q hy).1 ∘ₗ
            (obsLineAction (R := R) A.lab I g⁻¹).hom := by
      intro w e hw hh
      subst e
      rfl
    exact k.symm.trans (aux _ hyinv hinvW (act_inv_cancel A I g y'))

/-! ## The glued frame -/

theorem exists_glued_frame (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
    (hO : ImplicitAtlas.Full.GA.LocallyOrientable A)
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (σ0 : (gluedOpen A R hU hO hm hlines u hF F).obj U),
      (∀ (y : X) (hy : y ∈ U),
        Function.Bijective (fun r : R => r • gluedValue A R hU hO hm hlines u hF F U y hy σ0)) ∧
      ∀ (V : Opens X) (hV : V ≤ U) (f : V → R) (σ : ∀ y : V, F.fibre y.1),
        (∀ y : V, σ y = f y • gluedValue A R hU hO hm hlines u hF F U y.1 (hV y.2) σ0) →
          (σ ∈ compatibleFamilies A R F V ↔ IsLocallyConstant f) := by
  obtain ⟨I, y0c, hy0reg, p0⟩ := A.covering x
  let y0 : A.Regular I := ⟨y0c, hy0reg⟩
  obtain ⟨W, hWo, hy0, τ, hfree, hreg, huniq, hinv⟩ :=
    exists_equivariant_frame A R hlines I y0 x p0
  let U : Opens X := ⟨(RegularZero.pr₁ A I) '' ((RegularZero.pr₂ A I) ⁻¹' W),
    RegularZero.pr₁_isOpenMap A I _ (hWo.preimage (RegularZero.pr₂ A I).continuous)⟩
  have memU : ∀ x' : X, x' ∈ U ↔
      ∃ y : A.Regular I, y ∈ W ∧ ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x') := by
    intro x'
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.chart, hz, z.foot⟩
    · rintro ⟨y, hy, p⟩
      exact ⟨⟨x', y, p⟩, hy, rfl⟩
  have hxU : x ∈ U := (memU x).mpr ⟨y0, hy0, p0⟩
  have hchoose : ∀ x' : U,
      ∃ y : A.Regular I, y ∈ W ∧ ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x'.1) :=
    fun x' => (memU x'.1).mp x'.2
  choose yy hyy pyy using hchoose
  let σ0 : ∀ x' : U, F.fibre x'.1 := fun x' =>
    (F.identify I x'.1 (yy x') (pyy x')).symm (τ (yy x') (hyy x'))
  have key0 : ∀ (x' : U) (y : A.Regular I) (hy : y ∈ W)
      (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x'.1)),
      F.identify I x'.1 y p (σ0 x') = τ y hy := by
    intro x' y hy p
    obtain ⟨g, hg⟩ := act_over A I x'.1 (yy x') y (pyy x') p
    rw [identify_chartMap A R F I g x'.1 (yy x') y hg (pyy x') p (σ0 x')]
    have e : F.identify I x'.1 (yy x') (pyy x') (σ0 x') = τ (yy x') (hyy x') :=
      LinearEquiv.apply_symm_apply _ _
    rw [e]
    exact (hinv g (yy x') y (hyy x') hy hg x'.1 p).symm
  -- regularity in the chart `I`
  have hA : IsRegularSection A I R (overSet A I U) (chartFamily A R F U σ0 I) := by
    refine isRegularSection_of_eq_smul A R I _ _ fun z0 => ?_
    obtain ⟨y, hy, p⟩ := (memU z0.1.base).mp z0.2
    obtain ⟨g, hg⟩ := act_over A I _ y z0.1.chart p z0.1.foot
    have hz0 : z0.1.chart ∈ regCont A I g⁻¹ ⁻¹' W := by
      show A.regularAct I g⁻¹ z0.1.chart ∈ W
      rw [← hg, inv_act_cancel]
      exact hy
    refine ⟨regCont A I g⁻¹ ⁻¹' W, hWo.preimage (regCont A I g⁻¹).continuous, hz0,
      {z : RegularZero A I | invPt A I g z ∈ {z : RegularZero A I | z.chart ∈ W}},
      transFam A R I g {z : RegularZero A I | z.chart ∈ W} (fun z => τ z.1.chart z.2),
      isRegularSection_trans A R I g _ _ hreg, 1, fun z hz => ⟨hz, ?_⟩⟩
    rw [one_smul]
    have py : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I (A.regularAct I g⁻¹ z.1.chart).val (A.base z.1.base) :=
      footTransport A I _ _ z.1.foot g⁻¹
    show F.identify I z.1.base z.1.chart z.1.foot (σ0 ⟨z.1.base, z.2⟩) = _
    rw [identify_chartMap A R F I g z.1.base (A.regularAct I g⁻¹ z.1.chart) z.1.chart
        (act_inv_cancel A I g z.1.chart) py z.1.foot]
    exact congrArg (fun t => (chartMap A R I g (A.regularAct I g⁻¹ z.1.chart) z.1.chart
        (act_inv_cancel A I g z.1.chart)).hom ∘ₗ t ∘ₗ
        (obsLineAction (R := R) A.lab I g⁻¹).hom) (key0 ⟨z.1.base, z.2⟩ _ hz py)
  -- regularity in the charts above `I`
  have hB : ∀ K : Finset ι, I ⊆ K →
      IsRegularSection A K R (overSet A K U) (chartFamily A R F U σ0 K) := by
    intro K h w0
    obtain ⟨y, hyK, py⟩ := (A.compatible.2.1 ∅ I K (Finset.empty_subset I) h w0.1.chart.val
      (A.base w0.1.base)).mp w0.1.foot
    have hyreg : y ∈ A.charts.reg I := by
      obtain ⟨y', _, p'⟩ := (memU _).mp w0.2
      exact regular_of_foot A I _ y' p' y py
    let y1 : A.Regular I := ⟨y, hyreg⟩
    obtain ⟨c⟩ := hm I K h y1 w0.1.chart hyK
    let z1 : overSet A I U := ⟨⟨w0.1.base, y1, py⟩, w0.2⟩
    refine regular_normalExtension_at A R u.toNormalProductLaws I K h (overSet A I U)
      (chartFamily A R F U σ0 I) hA (overSet A K U) (chartFamily A R F U σ0 K) w0 z1 c
      Set.univ isOpen_univ (Set.mem_univ _) ?_
    intro w _ hw
    obtain ⟨h1, h2, h3⟩ := zero_of_chart A h c w.1.chart hw w.1.base w.1.foot
    obtain ⟨c', hc'⟩ := exists_model_at A h c (c.chart w.1.chart).1 w.1.chart hw h3 h1
    refine ⟨⟨⟨w.1.base, (c.chart w.1.chart).1, h2⟩, w.2⟩, h1, c', hc', ?_⟩
    exact identify_eq_normalExtension A R F I K h _ _ _ h2 h1 w.1.foot c' _
  -- regularity in an arbitrary chart
  have hC : ∀ J : Finset ι,
      IsRegularSection A J R (overSet A J U) (chartFamily A R F U σ0 J) := by
    intro J
    refine isRegularSection_of_eq_smul A R J _ _ fun z0 => ?_
    have hIK : I ⊆ I ∪ J := Finset.subset_union_left
    have hJK : J ⊆ I ∪ J := Finset.subset_union_right
    have hx' : ∃ w : A.charts.space (I ∪ J),
        ImplicitAtlas.Full.GA.Foot A.transitions ∅ (I ∪ J) w (A.base z0.1.base) := by
      obtain ⟨y, _, p⟩ := (memU _).mp z0.2
      have hxK : A.base z0.1.base ∈ A.charts.foot ∅ (I ∪ J) := by
        rw [← A.compatible.2.2.2.2.1 ∅ I J (Finset.empty_subset I) (Finset.empty_subset J)]
        exact ⟨foot_mem A I p, foot_mem A J z0.1.foot⟩
      obtain ⟨⟨w, hz⟩, hw⟩ :=
        A.transitions.surj ∅ (I ∪ J) (Finset.empty_subset _) ⟨_, hxK⟩
      exact ⟨w, Finset.empty_subset _, hz, congrArg Subtype.val hw⟩
    obtain ⟨w0, q1, q2⟩ := exists_zero_above A J (I ∪ J) hJK z0.1.chart z0.1.base z0.1.foot hx'
    obtain ⟨dm⟩ := hm J (I ∪ J) hJK z0.1.chart w0 q1
    obtain ⟨WJ, hWJo, hzJ, τJ, hfJ, hrJ, _⟩ := exists_local_frame A R hlines J z0.1.chart
    obtain ⟨WK, hWKo, hwK, τK, hfK, _, huK⟩ := exists_local_frame A R hlines (I ∪ J) w0
    let T : Set (RegularZero A (I ∪ J)) :=
      {w | w.base ∈ U ∧ w.chart ∈ dm.chart.source ∧ (dm.chart w.chart).1 ∈ WJ}
    have hT : ∀ w : T,
        ImplicitAtlas.Full.GA.Foot A.transitions J (I ∪ J) w.1.chart.val (dm.chart w.1.chart).1.val ∧
        ImplicitAtlas.Full.GA.Foot A.transitions ∅ J (dm.chart w.1.chart).1.val (A.base w.1.base) ∧
        dm.chart w.1.chart = ((dm.chart w.1.chart).1, 0) :=
      fun w => zero_of_chart A hJK dm w.1.chart w.2.2.1 w.1.base w.1.foot
    have hmodel : ∀ w : T,
        ∃ c' : NormalModel A J (I ∪ J) (dm.chart w.1.chart).1 w.1.chart, c'.chart = dm.chart :=
      fun w => exists_model_at A hJK dm _ _ w.2.2.1 (hT w).2.2 (hT w).1
    choose cm hcm using hmodel
    let e : ∀ w : T, ObsLine A.lab (I ∪ J) R →ₗ[R] chartLine A (I ∪ J) w.1.chart R := fun w =>
      normalExtension A R u.toNormalProductLaws J (I ∪ J) hJK (dm.chart w.1.chart).1 w.1.chart
        (hT w).1 (cm w) (τJ _ w.2.2.2)
    have he : IsRegularSection A (I ∪ J) R T e := by
      intro w1
      refine regular_normalExtension_at A R u.toNormalProductLaws J (I ∪ J) hJK
        {z : RegularZero A J | z.chart ∈ WJ} (fun z => τJ z.1.chart z.2) hrJ T e w1
        ⟨⟨w1.1.base, (dm.chart w1.1.chart).1, (hT w1).2.1⟩, w1.2.2.2⟩ (cm w1)
        Set.univ isOpen_univ (Set.mem_univ _) ?_
      intro w _ _
      exact ⟨⟨⟨w.1.base, (dm.chart w.1.chart).1, (hT w).2.1⟩, w.2.2.2⟩, (hT w).1, cm w,
        (hcm w).trans (hcm w1).symm, rfl⟩
    have hs : IsRegularSection A (I ∪ J) R T
        (fun w => chartFamily A R F U σ0 (I ∪ J) ⟨w.1, w.2.1⟩) :=
      isRegularSection_mono (S := overSet A (I ∪ J) U) (S' := T) (fun _ hw => hw.1)
        (hB (I ∪ J) hIK)
    have w0T : (⟨z0.1.base, w0, q2⟩ : RegularZero A (I ∪ J)) ∈ T := by
      refine ⟨z0.2, dm.atSource, ?_⟩
      show (dm.chart w0).1 ∈ WJ
      rw [dm.atPoint]
      exact hzJ
    obtain ⟨N1, hN1, hw1, r1, h1⟩ := huK T _ hs ⟨_, w0T⟩ hwK
    obtain ⟨N2, hN2, hw2, r2, h2⟩ := huK T _ he ⟨_, w0T⟩ hwK
    have hegen : Function.Bijective (fun r : R => r • e ⟨_, w0T⟩) := by
      have this : (fun r : R => r • e ⟨_, w0T⟩) =
          (normalExtension A R u.toNormalProductLaws J (I ∪ J) hJK _ _ (hT ⟨_, w0T⟩).1
            (cm ⟨_, w0T⟩)) ∘ (fun r : R => r • τJ _ w0T.2.2) := by
        funext r
        exact (map_smul _ r _).symm
      rw [this]
      exact (u.extension_bijective J (I ∪ J) hJK _ _ _ _).comp (hfJ _ _)
    obtain ⟨a, ha⟩ := hegen.surjective (τK w0 hwK)
    have e2 : e ⟨_, w0T⟩ = r2 • τK w0 hwK := h2 ⟨_, w0T⟩ hw2 hwK
    have har : a * r2 = 1 := by
      have this : (fun r : R => r • τK w0 hwK) (a * r2) = (fun r : R => r • τK w0 hwK) 1 := by
        show (a * r2) • τK w0 hwK = (1 : R) • τK w0 hwK
        rw [one_smul, mul_smul, ← e2]
        exact ha
      exact (hfK w0 hwK).injective this
    have key : ∀ w : T, w.1.chart ∈ N1 → w.1.chart ∈ N2 → w.1.chart ∈ WK →
        F.identify J w.1.base (dm.chart w.1.chart).1 (hT w).2.1 (σ0 ⟨w.1.base, w.2.1⟩) =
          (r1 * a) • τJ (dm.chart w.1.chart).1 w.2.2.2 := by
      intro w m1 m2 m3
      have s1 := h1 w m1 m3
      have s2 := h2 w m2 m3
      have s3 : chartFamily A R F U σ0 (I ∪ J) ⟨w.1, w.2.1⟩ = (r1 * a) • e w := by
        rw [s1, s2, smul_smul, mul_assoc, har, mul_one]
      apply (u.extension_bijective J (I ∪ J) hJK _ _ (hT w).1 (cm w)).injective
      rw [map_smul]
      exact (identify_eq_normalExtension A R F J (I ∪ J) hJK _ _ _ (hT w).2.1 (hT w).1
        w.1.foot (cm w) _).symm.trans s3
    have key' : ∀ w : T, w.1.chart ∈ N1 → w.1.chart ∈ N2 → w.1.chart ∈ WK →
        ∀ (y : A.Regular J), y = (dm.chart w.1.chart).1 →
        ∀ (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ J y.val (A.base w.1.base)) (hy : y ∈ WJ),
          F.identify J w.1.base y p (σ0 ⟨w.1.base, w.2.1⟩) = (r1 * a) • τJ y hy := by
      intro w m1 m2 m3 y hy p hyW
      subst hy
      exact key w m1 m2 m3
    let O : Set (A.Regular (I ∪ J)) := N1 ∩ N2 ∩ WK
    have hOo : IsOpen O := (hN1.inter hN2).inter hWKo
    let N3 : Set (A.Regular J) := WJ ∩
      (fun y => (y, (0 : E A.lab ((I ∪ J) \ J)))) ⁻¹' (dm.chart.target ∩ dm.chart.symm ⁻¹' O)
    have hN3 : IsOpen N3 := hWJo.inter ((dm.chart.isOpen_inter_preimage_symm hOo).preimage
      (continuous_id.prod_mk continuous_const))
    have hz3 : z0.1.chart ∈ N3 := by
      refine ⟨hzJ, ?_, ?_⟩
      · show (z0.1.chart, (0 : E A.lab ((I ∪ J) \ J))) ∈ dm.chart.target
        rw [← dm.atPoint]
        exact dm.chart.map_source dm.atSource
      · show dm.chart.symm (z0.1.chart, 0) ∈ O
        rw [← dm.atPoint, dm.chart.left_inv dm.atSource]
        exact ⟨⟨hw1, hw2⟩, hwK⟩
    refine ⟨N3, hN3, hz3, {z : RegularZero A J | z.chart ∈ WJ}, fun z => τJ z.1.chart z.2,
      hrJ, r1 * a, fun z hz => ⟨hz.1, ?_⟩⟩
    obtain ⟨w, hwsrc, hdw, hwsymm, _, q4⟩ :=
      zero_lift A hJK dm z.1.chart hz.2.1 z.1.base z.1.foot
    have hwO : w ∈ O := by
      rw [hwsymm]
      exact hz.2.2
    have hwJ : (dm.chart w).1 = z.1.chart := by rw [hdw]
    have hwT : (⟨z.1.base, w, q4⟩ : RegularZero A (I ∪ J)) ∈ T := by
      refine ⟨z.2, hwsrc, ?_⟩
      show (dm.chart w).1 ∈ WJ
      rw [hwJ]
      exact hz.1
    exact key' ⟨_, hwT⟩ hwO.1.1 hwO.1.2 hwO.2 z.1.chart hwJ.symm z.1.foot hz.1
  refine ⟨U, hxU, (⟨σ0, hC⟩ : compatibleFamilies A R F U), ?_, ?_⟩
  · intro y hy
    have this : Function.Bijective (fun r : R => r • σ0 ⟨y, hy⟩) := by
      refine bijective_smul_of_equiv R (F.identify I y (yy ⟨y, hy⟩) (pyy ⟨y, hy⟩)) _ ?_
      have e : F.identify I y (yy ⟨y, hy⟩) (pyy ⟨y, hy⟩) (σ0 ⟨y, hy⟩) =
          τ (yy ⟨y, hy⟩) (hyy ⟨y, hy⟩) := LinearEquiv.apply_symm_apply _ _
      rw [e]
      exact hfree _ _
    exact this
  · intro V hV f σ hσ
    have hσ' : ∀ v : V, σ v = f v • σ0 ⟨v.1, hV v.2⟩ := hσ
    constructor
    · intro hc
      rw [IsLocallyConstant.iff_exists_open]
      intro v0
      obtain ⟨y, hy, p⟩ := (memU v0.1).mp (hV v0.2)
      let z0 : overSet A I V := ⟨⟨v0.1, y, p⟩, v0.2⟩
      obtain ⟨N, hN, hzN, r, hr⟩ := huniq (overSet A I V) _ (hc I) z0 hy
      have val : ∀ (v : V) (y' : A.Regular I), y' ∈ N → y' ∈ W →
          ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y'.val (A.base v.1) → f v = r := by
        intro v y' hyN hyW p'
        have k := hr ⟨⟨v.1, y', p'⟩, v.2⟩ hyN hyW
        change F.identify I v.1 y' p' (σ v) = r • τ y' hyW at k
        have k' : F.identify I v.1 y' p' (σ v) = f v • τ y' hyW := by
          rw [hσ' v]
          exact (map_smul (F.identify I v.1 y' p') (f v) _).trans
            (congrArg (fun t => f v • t) (key0 ⟨v.1, hV v.2⟩ y' hyW p'))
        exact (hfree y' hyW).injective (k'.symm.trans k)
      refine ⟨Subtype.val ⁻¹' ((RegularZero.pr₁ A I) '' ((RegularZero.pr₂ A I) ⁻¹' (N ∩ W))),
        ?_, ⟨⟨v0.1, y, p⟩, ⟨hzN, hy⟩, rfl⟩, ?_⟩
      · exact (RegularZero.pr₁_isOpenMap A I _ ((hN.inter hWo).preimage
          (RegularZero.pr₂ A I).continuous)).preimage continuous_subtype_val
      · rintro v ⟨z, hz, ez⟩
        have pz : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I z.chart.val (A.base v.1) := by
          have pz := z.foot
          have eb : z.base = v.1 := ez
          rwa [eb] at pz
        rw [val v z.chart hz.1 hz.2 pz, val v0 y hzN hy p]
    · intro hf J
      refine isRegularSection_of_eq_smul A R J _ _ fun z0 => ?_
      have hOo : IsOpen (Subtype.val '' (f ⁻¹' {f ⟨z0.1.base, z0.2⟩}) : Set X) :=
        V.2.isOpenMap_subtype_val _ (hf _)
      obtain ⟨N, hN, hz0N, hN'⟩ := exists_nbhd_base A J z0.1 _ hOo
        ⟨⟨_, z0.2⟩, rfl, rfl⟩
      refine ⟨N, hN, hz0N, overSet A J U, chartFamily A R F U σ0 J, hC J,
        f ⟨z0.1.base, z0.2⟩, fun z hz => ⟨hV z.2, ?_⟩⟩
      obtain ⟨v, hv, ev⟩ := hN' z.1 hz
      have hfc : f ⟨z.1.base, z.2⟩ = f ⟨z0.1.base, z0.2⟩ := by
        have this : v = ⟨z.1.base, z.2⟩ := Subtype.ext ev
        rw [← this]
        exact hv
      show F.identify J z.1.base z.1.chart z.1.foot (σ ⟨z.1.base, z.2⟩) =
        f ⟨z0.1.base, z0.2⟩ •
          F.identify J z.1.base z.1.chart z.1.foot (σ0 ⟨z.1.base, hV z.2⟩)
      rw [hσ' ⟨z.1.base, z.2⟩, hfc]
      exact map_smul (F.identify J z.1.base z.1.chart z.1.foot) _ _

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection

end

import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension

/-!
# Chart lines of a shrunken atlas (Pardon Lemma 5.2.2, frames part)

The regular locus of a shrunken chart is an open subset of the original regular locus, so point
excision identifies the orientation lines `o_{X'^reg_I, y} ≅ o_{X^reg_I, y}`.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shr

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  {d : ℤ} {A : GA.Atlas X ι d} {Sh : GA.Shrinking A} {hv : GA.ShrinkValid Sh}

/-- The inclusion of the shrunken regular locus into the original one. -/
def g (I : Finset ι) : C((A.shrink Sh hv).Regular I, A.Regular I) :=
  ⟨fun y => ⟨y.val.val, (Sh.reg_sub I y.property).1⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem g_openEmbedding (I : Finset ι) : IsOpenEmbedding (g (hv := hv) I) := by
  have h1 : IsOpenEmbedding (fun y : (A.shrink Sh hv).Regular I => (y.val.val : A.charts.space I)) :=
    (Sh.space_open I).isOpenEmbedding_subtypeVal.comp
      ((A.shrink Sh hv).reg_open I).isOpenEmbedding_subtypeVal
  have h2 : IsOpenEmbedding (Subtype.val : A.Regular I → A.charts.space I) :=
    (A.reg_open I).isOpenEmbedding_subtypeVal
  exact (IsOpenEmbedding.of_comp_iff _ h2).mp h1

theorem g_injective (I : Finset ι) : Function.Injective (g (hv := hv) I) :=
  (g_openEmbedding I).injective

theorem g_bd (I : Finset ι) (y : (A.shrink Sh hv).Regular I) :
    y.val ∈ (A.shrink Sh hv).charts.bd I ↔ (g I y).val ∈ A.charts.bd I := Iff.rfl

theorem gb_openEmbedding (I : Finset ι) :
    IsOpenEmbedding (boundaryRegularMap (A.shrink Sh hv) A I (g I) (g_bd I)) :=
  (g_openEmbedding (hv := hv) I).restrictPreimage {z : A.Regular I | z.val ∈ A.charts.bd I}

theorem gb_mapsTo (I : Finset ι) (y : (A.shrink Sh hv).Regular I)
    (hy : y.val ∈ (A.shrink Sh hv).charts.bd I) :
    Set.MapsTo (boundaryRegularMap (A.shrink Sh hv) A I (g I) (g_bd I))
      ({(⟨y, hy⟩ : BoundaryRegular (A.shrink Sh hv) I)}ᶜ)
      ({(⟨g I y, hy⟩ : BoundaryRegular A I)}ᶜ) :=
  fun _ hz h => hz ((gb_openEmbedding I).injective h)

theorem g_mapsTo (I : Finset ι) (y : (A.shrink Sh hv).Regular I) :
    Set.MapsTo (g (hv := hv) I) ({y}ᶜ) ({g I y}ᶜ) :=
  fun _ hz h => hz (g_injective I h)

variable (R : Type) [CommRing R]

theorem bijective_eqToHom {L L' : ModuleCat.{0} R} (h : L = L') :
    Function.Bijective (eqToHom h).hom := by
  subst h
  exact Function.bijective_id

theorem chartPush_bijective (I : Finset ι) (y : (A.shrink Sh hv).Regular I) :
    Function.Bijective (chartPush (A.shrink Sh hv) A R I (g I) (g_injective I) (g_bd I) rfl y) := by
  unfold chartPush
  split_ifs with hy
  · simp only [ModuleCat.hom_comp, LinearMap.coe_comp]
    refine (((bijective_eqToHom R _).comp (bijective_eqToHom R _)).comp ?_).comp
      (bijective_eqToHom R _)
    exact HA.Impl.LocalCross.pointMap_bijective (R := R) _ (gb_openEmbedding I)
      (⟨y, hy⟩ : BoundaryRegular (A.shrink Sh hv) I) (⟨g I y, hy⟩ : BoundaryRegular A I) rfl _
      (gb_mapsTo I y hy)
  · simp only [ModuleCat.hom_comp, LinearMap.coe_comp]
    refine (((bijective_eqToHom R _).comp (bijective_eqToHom R _)).comp ?_).comp
      (bijective_eqToHom R _)
    exact HA.Impl.LocalCross.pointMap_bijective (R := R) _ (g_openEmbedding I) y (g I y) rfl _
      (g_mapsTo I y)

/-- The orientation line of the shrunken chart is that of the original one. -/
def kappa (I : Finset ι) (y : (A.shrink Sh hv).Regular I) :
    chartLine (A.shrink Sh hv) I y R ≃ₗ[R] chartLine A I (g I y) R :=
  LinearEquiv.ofBijective _ (chartPush_bijective R I y)

variable {R}

theorem eqToHom_cancel {L L' : ModuleCat.{0} R} (h : L = L') (v : L') :
    (eqToHom h).hom ((eqToHom h.symm).hom v) = v := by
  subst h
  rfl

theorem kappa_of_bd (I : Finset ι) (y : (A.shrink Sh hv).Regular I)
    (hy : y.val ∈ (A.shrink Sh hv).charts.bd I) (v : chartLine (A.shrink Sh hv) I y R) :
    kappa R I y v = (eqToHom (chartLine_of_bd A I (g I y) hy R).symm).hom
      (HA.pointMap R (⟨y, hy⟩ : BoundaryRegular (A.shrink Sh hv) I)
        (⟨g I y, hy⟩ : BoundaryRegular A I) (regDim A I - 1)
        (boundaryRegularMap (A.shrink Sh hv) A I (g I) (g_bd I)) (gb_mapsTo I y hy)
        ((eqToHom (chartLine_of_bd (A.shrink Sh hv) I y hy R)).hom v)) := by
  change chartPush (A.shrink Sh hv) A R I (g I) (g_injective I) (g_bd I) rfl y v = _
  unfold chartPush
  rw [dif_pos hy]
  simp only [eqToHom_refl, Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

theorem kappa_of_not_bd (I : Finset ι) (y : (A.shrink Sh hv).Regular I)
    (hy : y.val ∉ (A.shrink Sh hv).charts.bd I) (v : chartLine (A.shrink Sh hv) I y R) :
    kappa R I y v = (eqToHom (chartLine_of_not_bd A I (g I y) hy R).symm).hom
      (HA.pointMap R y (g I y) (regDim A I) (g I) (g_mapsTo I y)
        ((eqToHom (chartLine_of_not_bd (A.shrink Sh hv) I y hy R)).hom v)) := by
  change chartPush (A.shrink Sh hv) A R I (g I) (g_injective I) (g_bd I) rfl y v = _
  unfold chartPush
  rw [dif_neg hy]
  simp only [eqToHom_refl, Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

theorem kappa_transport (I : Finset ι) (y : (A.shrink Sh hv).Regular I) (γ : Gamma A.lab I)
    (v : chartLine (A.shrink Sh hv) I y R) :
    kappa R I ((A.shrink Sh hv).regularAct I γ y)
        (chartTransport (A.shrink Sh hv) R I y γ v) =
      chartTransport A R I (g I y) γ (kappa R I y v) := by
  by_cases hy : y.val ∈ (A.shrink Sh hv).charts.bd I
  · have hy' : ((A.shrink Sh hv).regularAct I γ y).val ∈ (A.shrink Sh hv).charts.bd I :=
      (regularAct_mem_bd_iff (A.shrink Sh hv) I y γ).2 hy
    rw [chartTransport_of_bd (A.shrink Sh hv) R I y hy γ,
      chartTransport_of_bd A R I (g I y) hy γ]
    simp only [LinearMap.comp_apply]
    rw [kappa_of_bd I _ hy', kappa_of_bd I y hy, eqToHom_cancel, eqToHom_cancel]
    refine congrArg _ ?_
    unfold boundaryTransport
    refine (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _ _ _ _).symm.trans
      (Eq.trans ?_ (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _ _ _ _))
    rfl
  · have hy' : ((A.shrink Sh hv).regularAct I γ y).val ∉ (A.shrink Sh hv).charts.bd I :=
      (regularAct_mem_bd_iff (A.shrink Sh hv) I y γ).not.2 hy
    rw [chartTransport_of_not_bd (A.shrink Sh hv) R I y hy γ,
      chartTransport_of_not_bd A R I (g I y) hy γ]
    simp only [LinearMap.comp_apply]
    rw [kappa_of_not_bd I _ hy', kappa_of_not_bd I y hy, eqToHom_cancel, eqToHom_cancel]
    refine congrArg _ ?_
    unfold interiorTransport
    refine (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _ _ _ _).symm.trans
      (Eq.trans ?_ (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _ _ _ _))
    rfl

theorem kappa_action (I : Finset ι) (y : (A.shrink Sh hv).Regular I) (γ : Gamma A.lab I)
    (h : (A.shrink Sh hv).charts.act I γ y.val = y.val)
    (h' : A.charts.act I γ (g (hv := hv) I y).val = (g I y).val)
    (v : chartLine (A.shrink Sh hv) I y R) :
    kappa R I y ((chartLineAction (A.shrink Sh hv) I y γ h).hom v) =
      (chartLineAction A I (g I y) γ h').hom (kappa R I y v) := by
  by_cases hy : y.val ∈ (A.shrink Sh hv).charts.bd I
  · have hy' : (g (hv := hv) I y).val ∈ A.charts.bd I := hy
    unfold chartLineAction
    rw [dif_pos hy, dif_pos hy']
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [kappa_of_bd I y hy, kappa_of_bd I y hy, eqToHom_cancel, eqToHom_cancel]
    refine congrArg _ ?_
    unfold boundaryLineAction
    refine (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _
      (bdCont_mapsTo (A.shrink Sh hv) I y hy γ h) (gb_mapsTo I y hy) _).symm.trans
      (Eq.trans ?_ (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _
        (gb_mapsTo I y hy) (bdCont_mapsTo A I (g I y) hy' γ h') _))
    rfl
  · have hy' : (g (hv := hv) I y).val ∉ A.charts.bd I := hy
    unfold chartLineAction
    rw [dif_neg hy, dif_neg hy']
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [kappa_of_not_bd I y hy, kappa_of_not_bd I y hy, eqToHom_cancel, eqToHom_cancel]
    refine congrArg _ ?_
    unfold interiorLineAction
    refine (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _
      (regCont_mapsTo (A.shrink Sh hv) I y γ h) (g_mapsTo I y) _).symm.trans
      (Eq.trans ?_ (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _
        (g_mapsTo I y) (regCont_mapsTo A I (g I y) γ h') _))
    rfl

/-! ## Footprints -/

theorem shrink_foot (I J : Finset ι) (y : Sh.charts.space J) (x : Sh.charts.space I)
    (p : GA.Foot Sh.transitions I J y x) : GA.Foot A.transitions I J y.val x.val := by
  obtain ⟨h, z, e⟩ := p
  exact ⟨h, z, congrArg Subtype.val e⟩

theorem foot_of_shrink (I J : Finset ι) (y : Sh.charts.space J) (x : Sh.charts.space I)
    (p : GA.Foot A.transitions I J y.val x.val) : GA.Foot Sh.transitions I J y x := by
  obtain ⟨h, z, e⟩ := p
  exact ⟨h, z, Subtype.ext e⟩

theorem down (I : Finset ι) (x : X) (y : (A.shrink Sh hv).Regular I)
    (p : GA.Foot (A.shrink Sh hv).transitions ∅ I y.val ((A.shrink Sh hv).base x)) :
    GA.Foot A.transitions ∅ I (g I y).val (A.base x) :=
  shrink_foot ∅ I y.val ((A.shrink Sh hv).base x) p

/-! ## The frames of the shrunken atlas -/

variable {O : OrientationSystem X R}

variable (hv) in
/-- The frames of the shrunken atlas. -/
def frames (e : ChartIdentification A R O) : ChartIdentification (A.shrink Sh hv) R O :=
  fun I x y p => (e I x (g I y) (down I x y p)).trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R)) (kappa R I y).symm)

theorem frames_apply (e : ChartIdentification A R O) (I : Finset ι) (x : X)
    (y : (A.shrink Sh hv).Regular I)
    (p : GA.Foot (A.shrink Sh hv).transitions ∅ I y.val ((A.shrink Sh hv).base x))
    (s : O.fiber x) (w : ObsLine A.lab I R) :
    kappa R I y (frames hv e I x y p s w) = e I x (g I y) (down I x y p) s w :=
  LinearEquiv.apply_symm_apply (kappa R I y) _

theorem locallyOrientableOver_shrink (R : Type) [CommRing R] (hlo : LocallyOrientableOver A R) :
    LocallyOrientableOver (A.shrink Sh hv) R := by
  intro I x hx γ h f
  have hx' : (g (hv := hv) I x).val ∈ GA.extraZero A.charts ∅ I := hx
  have h' : A.charts.act I γ (g (hv := hv) I x).val = (g I x).val := congrArg Subtype.val h
  let f' : ObsLine A.lab I R ⟶ chartLine A I (g (hv := hv) I x) R :=
    ModuleCat.ofHom ((kappa R I x).toLinearMap ∘ₗ f.hom)
  have hf : ∀ u, f'.hom u = kappa R I x (f.hom u) := fun _ => rfl
  have key := hlo I (g I x) hx' γ h' f'
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  apply (kappa R I x).injective
  have k := congrArg (fun m => m.hom w) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k ⊢
  rw [hf, hf] at k
  rw [kappa_action I x γ h h']
  exact k

theorem locallyOrientable_shrink (hlo : LocallyOrientable A) :
    LocallyOrientable (A.shrink Sh hv) :=
  locallyOrientableOver_shrink ℤ hlo

theorem equivariant_shrink (e : ChartIdentification A R O)
    (he : EquivariantIdentification A R O e) :
    EquivariantIdentification (A.shrink Sh hv) R O (frames hv e) := by
  constructor
  · intro I x y p γ p' v w
    apply (kappa R I ((A.shrink Sh hv).regularAct I γ y)).injective
    rw [kappa_transport, frames_apply]
    refine Eq.trans ?_ (congrArg _ (frames_apply e I x y p v w).symm)
    exact he.1 I x (g I y) (down I x y p) γ (down I x _ p') v w
  · intro I x y p γ h v w
    apply (kappa R I y).injective
    have h' : A.charts.act I γ (g (hv := hv) I y).val = (g I y).val := congrArg Subtype.val h
    rw [kappa_action I y γ h h']
    refine (frames_apply e I x y p v _).trans (Eq.trans ?_
      (congrArg _ (frames_apply e I x y p v w).symm))
    exact he.2 I x (g I y) (down I x y p) γ h' v w

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shr

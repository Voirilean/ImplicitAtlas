import ImplicitAtlas.Impl.Full.GA.OrientationDescent.Sections
import ImplicitAtlas.Impl.Full.HA.GermFamily.Main

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ImplicitAtlas.Full.GA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000
variable {ι X R : Type} [DecidableEq ι] [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
variable {d : ℤ} {A : Atlas X ι d} {O O' : OrientationSystem X R}
variable {e : OrientationIdentification A R O} {e' : OrientationIdentification A R O'}

private theorem same_fiber_orbit (x : X) (I : Finset ι)
    (y z : A.charts.space I) (p : Foot A.transitions ∅ I y (A.base x))
    (q : Foot A.transitions ∅ I z (A.base x)) :
    ∃ g : Gamma A.lab I, A.charts.act I g y = z := by
  obtain ⟨h,hy,he⟩ := p
  obtain ⟨_,hz,hz'⟩ := q
  have heq : A.transitions.psi ∅ I h ⟨y,hy⟩ = A.transitions.psi ∅ I h ⟨z,hz⟩ :=
    Subtype.ext (he.trans hz'.symm)
  obtain ⟨g,_,hg⟩ := (A.transitions.orbit ∅ I h ⟨y,hy⟩ ⟨z,hz⟩).mp heq
  exact ⟨g,hg⟩

private theorem ratio_same_chart (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') (x : X) (I : Finset ι)
    (y z : A.Regular I) (p : Foot A.transitions ∅ I y.val (A.base x))
    (q : Foot A.transitions ∅ I z.val (A.base x)) (v : O.fiber x) (v' : O'.fiber x)
    (h : e' I x y p v' = e I x y p v) :
    e' I x z q v' = e I x z q v := by
  obtain ⟨g,hg⟩ := same_fiber_orbit x I y.val z.val p q
  have hz : A.regularAct I g y = z := Subtype.ext hg
  subst z
  apply LinearMap.ext
  intro w
  have hw : (obsLineAction (R := R) A.lab I g).hom ((obsLineAction (R := R) A.lab I g⁻¹).hom w) = w := by
    have hh : obsLineAction (R := R) A.lab I g⁻¹ ≫ obsLineAction (R := R) A.lab I g = 𝟙 _ := by
      rw [← obsLineAction_mul, mul_inv_cancel, obsLineAction_one]
    exact ConcreteCategory.congr_hom hh w
  rw [← hw]
  let u := (obsLineAction (R := R) A.lab I g⁻¹).hom w
  change e' I x (A.regularAct I g y) q v' ((obsLineAction (R := R) A.lab I g).hom u) =
    e I x (A.regularAct I g y) q v ((obsLineAction (R := R) A.lab I g).hom u)
  rw [he'.2.1.1 I x y p g q v' u,he.2.1.1 I x y p g q v u,h]

private theorem ratio_transport (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') (x : X) (I J : Finset ι)
    (y : A.Regular I) (z : A.Regular J) (hIJ : I ⊆ J)
    (p : Foot A.transitions ∅ I y.val (A.base x))
    (q : Foot A.transitions I J z.val y.val)
    (pq : Foot A.transitions ∅ J z.val (A.base x)) (v : O.fiber x) (v' : O'.fiber x) :
    e' I x y p v' = e I x y p v ↔ e' J x z pq v' = e J x z pq v := by
  obtain ⟨u,hm,_,_,_,_,hs⟩ := he.2.2
  obtain ⟨u',_,_,_,_,_,hs'⟩ := he'.2.2
  have c := (hm I J hIJ y z q).some
  have h1 := hs I J hIJ y z x p q c v
  have h2 := hs' I J hIJ y z x p q c v'
  rw [h1,h2]
  exact (NormalComparison A R u I J hIJ y z q c).injective.eq_iff

private theorem ratio_independent (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') (x : X) (I J : Finset ι)
    (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions ∅ I y.val (A.base x))
    (q : Foot A.transitions ∅ J z.val (A.base x)) (v : O.fiber x) (v' : O'.fiber x)
    (h : e' I x y p v' = e I x y p v) :
    e' J x z q v' = e J x z q v := by
  classical
  let K := I ∪ J
  have ik : I ⊆ K := Finset.subset_union_left
  have jk : J ⊆ K := Finset.subset_union_right
  have hxI : A.base x ∈ A.charts.foot ∅ I := by
    obtain ⟨_,_,heq⟩ := p
    rw [← heq]
    exact Subtype.property _
  have hxJ : A.base x ∈ A.charts.foot ∅ J := by
    obtain ⟨_,_,heq⟩ := q
    rw [← heq]
    exact Subtype.property _
  have hxK : A.base x ∈ A.charts.foot ∅ K := by
    rw [← A.compatible.2.2.2.2.1 ∅ I J (Finset.empty_subset I) (Finset.empty_subset J)]
    exact ⟨hxI,hxJ⟩
  obtain ⟨w,hw⟩ := A.transitions.surj ∅ K (Finset.empty_subset K) ⟨A.base x,hxK⟩
  have pw : Foot A.transitions ∅ K w.val (A.base x) :=
    ⟨Finset.empty_subset K,w.property,congrArg Subtype.val hw⟩
  obtain ⟨a,pa,pax⟩ := (A.compatible.2.1 ∅ I K (Finset.empty_subset I) ik _ _).mp pw
  obtain ⟨b,pb,pbx⟩ := (A.compatible.2.1 ∅ J K (Finset.empty_subset J) jk _ _).mp pw
  obtain ⟨g,hg⟩ := same_fiber_orbit x I y.val a p pax
  obtain ⟨g',hg'⟩ := same_fiber_orbit x J z.val b q pbx
  have ha : a ∈ A.charts.reg I := hg ▸ A.charts.reg_act I g y.val y.property
  have hb : b ∈ A.charts.reg J := hg' ▸ A.charts.reg_act J g' z.val z.property
  have hwr : w.val ∈ A.charts.reg K := (A.lifts I K ik w.val a pa ha).1
  have hA := ratio_same_chart he he' x I y ⟨a,ha⟩ p pax v v' h
  have hW := (ratio_transport he he' x I K ⟨a,ha⟩ ⟨w.val,hwr⟩ ik pax pa pw v v').mp hA
  have hB := (ratio_transport he he' x J K ⟨b,hb⟩ ⟨w.val,hwr⟩ jk pbx pb pw v v').mpr hW
  exact ratio_same_chart he he' x J ⟨b,hb⟩ z pbx q v v' hB

private def orientationRatio (e : OrientationIdentification A R O) (e' : OrientationIdentification A R O')
    (x : X) : O.fiber x ≃ₗ[R] O'.fiber x :=
  (e (A.covering x).choose x
    ⟨(A.covering x).choose_spec.choose,(A.covering x).choose_spec.choose_spec.1⟩
    (A.covering x).choose_spec.choose_spec.2).trans
  (e' (A.covering x).choose x
    ⟨(A.covering x).choose_spec.choose,(A.covering x).choose_spec.choose_spec.1⟩
    (A.covering x).choose_spec.choose_spec.2).symm

private theorem orientationRatio_respects (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') (I : Finset ι) (x : X) (y : A.Regular I)
    (p : Foot A.transitions ∅ I y.val (A.base x)) (v : O.fiber x) :
    e' I x y p (orientationRatio e e' x v) = e I x y p v := by
  apply ratio_independent he he' x (A.covering x).choose I
    ⟨(A.covering x).choose_spec.choose,(A.covering x).choose_spec.choose_spec.1⟩ y
    (A.covering x).choose_spec.choose_spec.2 p
  simp [orientationRatio]


private theorem ratio_sections (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') (U : Opens X) (a : O.openModule.obj U) :
    HA.LocallyRepresented O'.openModule U
      (fun x => orientationRatio e e' x.val (HA.openGerm O.openModule U x.val x.property a)) := by
  intro x
  obtain ⟨I,y,hy,p⟩ := A.covering x.val
  let S : Set (RegularZero A I) := (RegularZero.pr₁ A I) ⁻¹' U.1
  have hs : IsOpen S := U.isOpen.preimage (RegularZero.pr₁ A I).continuous
  let z : S := ⟨⟨x.val,⟨y,hy⟩,p⟩,x.property⟩
  let s : ∀ z : S, O.fiber z.val.base :=
    fun t => HA.openGerm O.openModule U t.val.base t.property a
  have hleft : IsPulledBackSection O (fun t : S => t.val.base) s :=
    isPulledBackSection_germ O (RegularZero.pr₁ A I) U a
  have hright := (he.1 I S hs).1 s hleft
  have hleft' := (he'.1 I S hs).2 _ hright
  obtain ⟨W,hW,V,hV,b,hb⟩ := hleft' z
  let f : S → X := fun q => q.val.base
  have hf : IsOpenMap f := (RegularZero.pr₁_isOpenMap A I).comp hs.isOpenMap_subtype_val
  let H : Opens X := ⟨f '' W.1,hf _ W.isOpen⟩
  have hle : H ≤ V := by
    rintro y ⟨q,hq,rfl⟩
    exact hV ⟨q,hq⟩
  refine ⟨H,⟨z,hW,rfl⟩,O'.openModule.res V H hle b,?_⟩
  intro t ht
  obtain ⟨q,hq,hqt⟩ := ht
  have hqt' : t = ⟨q.val.base,q.property⟩ := Subtype.ext hqt.symm
  subst t
  have hq' := hb ⟨q,hq⟩
  rw [HA.openGerm_res]
  apply (e' I q.val.base q.val.chart q.val.foot).injective
  rw [orientationRatio_respects he he']
  change (e' I q.val.base q.val.chart q.val.foot).symm (e I q.val.base q.val.chart q.val.foot
    (HA.openGerm O.openModule U q.val.base q.property a)) =
    HA.openGerm O'.openModule V q.val.base (hV ⟨q,hq⟩) b at hq'
  simpa only [LinearEquiv.apply_symm_apply] using congrArg (e' I q.val.base q.val.chart q.val.foot) hq'

private def germEquiv (O : OrientationSystem X R) (U : Opens X) :
    O.openModule.obj U ≃ₗ[R] HA.germSections O.openModule U :=
  LinearEquiv.ofBijective _ (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf U)

private def ratioGermMap (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') (U : Opens X) :
    O.openModule.obj U →ₗ[R] HA.germSections O'.openModule U where
  toFun a := ⟨_,ratio_sections he he' U a⟩
  map_add' a b := by
    apply Subtype.ext
    funext x
    change orientationRatio e e' x.val (HA.openGerm O.openModule U x.val x.property (a+b)) =
      orientationRatio e e' x.val (HA.openGerm O.openModule U x.val x.property a) +
      orientationRatio e e' x.val (HA.openGerm O.openModule U x.val x.property b)
    rw [map_add,map_add]
  map_smul' r a := by
    apply Subtype.ext
    funext x
    change orientationRatio e e' x.val (HA.openGerm O.openModule U x.val x.property (r • a)) =
      r • orientationRatio e e' x.val (HA.openGerm O.openModule U x.val x.property a)
    rw [map_smul,map_smul]

private def ratioApp (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') (U : Opens X) :
    O.openModule.obj U ⟶ O'.openModule.obj U :=
  ModuleCat.ofHom ((germEquiv O' U).symm.toLinearMap.comp (ratioGermMap he he' U))

private theorem ratioApp_germ (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') (U : Opens X)
    (a : O.openModule.obj U) (x : X) (hx : x ∈ U) :
    HA.openGerm O'.openModule U x hx (ratioApp he he' U a) =
      orientationRatio e e' x (HA.openGerm O.openModule U x hx a) := by
  exact congrFun (congrArg Subtype.val ((germEquiv O' U).apply_symm_apply (ratioGermMap he he' U a))) ⟨x,hx⟩

private theorem section_ext (O : OrientationSystem X R) (U : Opens X)
    {a b : O.openModule.obj U}
    (h : ∀ x : U, HA.openGerm O.openModule U x.val x.property a =
      HA.openGerm O.openModule U x.val x.property b) : a = b :=
  (germEquiv O U).injective (Subtype.ext (funext h))

private def ratioMap (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') : O.openModule.Hom O'.openModule where
  app U := ratioApp he he' U.unop
  naturality U V f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply section_ext O'
    intro x
    change HA.openGerm O'.openModule V.unop x.val x.property
      (ratioApp he he' V.unop (O.openModule.res U.unop V.unop (leOfHom f.unop) a)) =
      HA.openGerm O'.openModule V.unop x.val x.property
      (O'.openModule.res U.unop V.unop (leOfHom f.unop) (ratioApp he he' U.unop a))
    rw [ratioApp_germ,HA.openGerm_res,HA.openGerm_res,ratioApp_germ]

private theorem ratioMap_stalk (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') (x : X) :
    OrientationSystem.fiberMap (O := O) (O' := O') (ratioMap he he') x =
    ModuleCat.ofHom (orientationRatio e e' x).toLinearMap := by
  apply colimit.hom_ext
  intro j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let U := j.unop.1
  have hx : x ∈ U := j.unop.2 (Set.mem_singleton x)
  change OrientationSystem.fiberMap (ratioMap he he') x
      (HA.openGerm O.openModule U x hx a) =
    orientationRatio e e' x (HA.openGerm O.openModule U x hx a)
  exact (HA.openGerm_map (ratioMap he he') U x hx a).trans (ratioApp_germ he he' U a x hx)

private theorem morphism_ext (φ ψ : O.openModule.Hom O'.openModule)
    (h : ∀ x : X, OrientationSystem.fiberMap φ x = OrientationSystem.fiberMap ψ x) : φ = ψ := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply section_ext O'
  intro x
  rw [← HA.openGerm_map,← HA.openGerm_map]
  exact ConcreteCategory.congr_hom (h x.val) _

private theorem ratioMap_respects (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') :
    RespectsOrientation e e' (ratioMap he he') := by
  intro I x y p v
  rw [ratioMap_stalk he he']
  exact orientationRatio_respects he he' I x y p v

private theorem ratioMap_isIso (he : CompatibleIdentification A R O e)
    (he' : CompatibleIdentification A R O' e') : IsIso (ratioMap he he') := by
  refine ⟨⟨ratioMap he' he, ?_, ?_⟩⟩
  · apply morphism_ext
    intro x
    unfold OrientationSystem.fiberMap
    rw [HA.aroundStalkMap_comp,HA.aroundStalkMap_id]
    change OrientationSystem.fiberMap (ratioMap he he') x ≫
      OrientationSystem.fiberMap (ratioMap he' he) x = 𝟙 _
    rw [ratioMap_stalk,ratioMap_stalk]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change orientationRatio e' e x (orientationRatio e e' x v) = v
    simp [orientationRatio]
  · apply morphism_ext
    intro x
    unfold OrientationSystem.fiberMap
    rw [HA.aroundStalkMap_comp,HA.aroundStalkMap_id]
    change OrientationSystem.fiberMap (ratioMap he' he) x ≫
      OrientationSystem.fiberMap (ratioMap he he') x = 𝟙 _
    rw [ratioMap_stalk,ratioMap_stalk]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change orientationRatio e e' x (orientationRatio e' e x v) = v
    simp [orientationRatio]

theorem orientation_unique_proof (A : Atlas X ι d) (R : Type) [CommRing R] :
    OrientationUniqueIsomorphism A R := by
  intro O O' e e' he he'
  refine ⟨ratioMap he he',⟨ratioMap_isIso he he',ratioMap_respects he he'⟩,?_⟩
  intro φ hφ
  apply morphism_ext
  exact hφ.2.fiber_unique (ratioMap_respects he he')

end ImplicitAtlas.Full.GA

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness
open ImplicitAtlas.Full.GA
theorem orientationUniqueIsomorphism :
    ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R], OrientationUniqueIsomorphism A R :=
  fun _ _ _ _ _ _ _ A R _ => orientation_unique_proof A R
end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness
end


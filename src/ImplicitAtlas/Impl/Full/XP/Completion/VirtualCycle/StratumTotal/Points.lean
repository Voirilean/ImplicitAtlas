import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Basic
import ImplicitAtlas.Impl.Full.HA.StalkKernel

/-! The degree zero values at points of the absolute and relative virtual complexes of an
orientable atlas, and local constancy of generators. -/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {X R : Type} [TopologicalSpace X] [CommRing R]

/-- A vector generates a module. -/
def Gen {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (a : M) : Prop :=
  ∀ b : M, ∃ r : R, r • a = b

theorem gen_map {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (hf : Function.Surjective f) {a : M} (ha : Gen (R := R) a) :
    Gen (R := R) (f a) := by
  intro b
  obtain ⟨c, rfl⟩ := hf b
  obtain ⟨r, hr⟩ := ha c
  exact ⟨r, by rw [← map_smul, hr]⟩

theorem gen_of_map {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f) {a : M} (ha : Gen (R := R) (f a)) :
    Gen (R := R) a := by
  intro b
  obtain ⟨r, hr⟩ := ha (f b)
  exact ⟨r, hf (by rw [map_smul, hr])⟩

/-- A linear map between modules both isomorphic to `R`, hitting a generator, is bijective. -/
theorem bijective_of_gen {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (eM : R ≃ₗ[R] M) (eN : R ≃ₗ[R] N) (f : M →ₗ[R] N)
    {a : M} (ha : Gen (R := R) (f a)) : Function.Bijective f := by
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨r, hr⟩ := ha b
    exact ⟨r • a, by rw [map_smul, hr]⟩
  refine ⟨?_, hsurj⟩
  let g : R →ₗ[R] R := eN.symm.toLinearMap ∘ₗ f ∘ₗ eM.toLinearMap
  have hg : Function.Surjective g :=
    eN.symm.surjective.comp (hsurj.comp eM.surjective)
  have key : ∀ r : R, g r = r * g 1 := fun r => by
    have := g.map_smul r 1
    simpa [smul_eq_mul] using this
  obtain ⟨c, hc⟩ := hg 1
  rw [key] at hc
  have gi : Function.Injective g := by
    intro x y hxy
    rw [key x, key y] at hxy
    calc x = x * (c * g 1) := by rw [hc, mul_one]
      _ = c * (x * g 1) := by ring
      _ = c * (y * g 1) := by rw [hxy]
      _ = y * (c * g 1) := by ring
      _ = y := by rw [hc, mul_one]
  intro x y hxy
  have h1 : g (eM.symm x) = g (eM.symm y) := by
    change eN.symm (f (eM (eM.symm x))) = eN.symm (f (eM (eM.symm y)))
    rw [eM.apply_symm_apply, eM.apply_symm_apply, hxy]
  exact eM.symm.injective (gi h1)

/-! ## Local bases of orientation systems -/

theorem local_basis (O : GA.OrientationSystem X R) (y : X) :
    ∃ (U : Opens X) (_ : y ∈ U) (g : O.openModule.obj U), ∀ (x : X) (hx : x ∈ U),
      Function.Bijective (fun r : R => r • HA.openGerm O.openModule U x hx g) := by
  obtain ⟨U, hyU, ⟨e⟩⟩ := O.rankOne y
  have hbij := ImplicitAtlas.Full.DR.DualSheaf.inverseOpenSection_bijective O.sheaf U
    (⊤ : Opens U)
  have himg : ImplicitAtlas.Full.DR.DualSheaf.img U (⊤ : Opens U) = U := by
    apply Opens.ext
    ext x
    exact ⟨fun ⟨z, _, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  let U' := ImplicitAtlas.Full.DR.DualSheaf.img U (⊤ : Opens U)
  let one : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj ⊤ :=
    (HA.toConstantOpen (ModuleCat.of R R)).app (op ⊤) (1 : R)
  obtain ⟨g, hg⟩ := hbij.2 (e.inv.app (op ⊤) one)
  change HA.restrictOpenSection O.openModule U ⊤ U' subset_rfl g = e.inv.app (op ⊤) one at hg
  have hyU' : y ∈ U' := by
    show y ∈ ImplicitAtlas.Full.DR.DualSheaf.img U (⊤ : Opens U)
    rw [himg]
    exact hyU
  refine ⟨U', hyU', g, fun x hx => ?_⟩
  have hxU : x ∈ U := ImplicitAtlas.Full.DR.DualSheaf.img_le U (⊤ : Opens U) hx
  -- value of the trivialization on a section over an open of `U`
  have key : ∀ (W : Opens U) (V : Opens X) (hV : Subtype.val '' W.1 ⊆ V.1) (hVU : V ≤ U')
      (a : O.openModule.obj V) (r : R),
      a = r • O.openModule.res U' V hVU g →
      HA.restrictOpenSection O.openModule U W V hV a =
        r • e.inv.app (op W) ((HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ W le_top one) := by
    intro W V hV hVU a r ha
    rw [ha, map_smul]
    congr 1
    have h1 := ConcreteCategory.congr_hom (HA.restrictOpenSection_representative O.openModule U W
      hVU hV) g
    have h2 := ConcreteCategory.congr_hom (HA.restrictOpenSection_res O.openModule U
      (le_top : W ≤ ⊤) U' subset_rfl) g
    have h3 := ConcreteCategory.congr_hom (e.inv.naturality (homOfLE (le_top : W ≤ ⊤)).op) one
    refine h1.trans (h2.symm.trans ?_)
    change (HA.restrictOpen O.openModule U).res ⊤ W le_top
      (HA.restrictOpenSection O.openModule U ⊤ U' subset_rfl g) = _
    rw [hg]
    exact h3.symm
  have inj : ∀ (W : Opens U) (r s : R) (w : U) (hw : w ∈ W),
      r • (HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ W le_top one =
        s • (HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ W le_top one → r = s := by
    intro W r s w hw h
    have h' := congrArg
      (ImplicitAtlas.Full.DR.DualSheaf.cval (ModuleCat.of R R) W w hw) h
    have c1 : ImplicitAtlas.Full.DR.DualSheaf.cval (ModuleCat.of R R) W w hw
        ((HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ W le_top one) = (1 : R) :=
      ImplicitAtlas.Full.DR.DualSheaf.cval_toConstant (ModuleCat.of R R) ⊤ w trivial (1 : R)
    rw [map_smul, map_smul, c1] at h'
    exact (mul_one r).symm.trans (h'.trans (mul_one s))
  constructor
  · intro r s hrs
    change r • HA.openGerm O.openModule U' x hx g = s • HA.openGerm O.openModule U' x hx g at hrs
    have h0 : HA.openGerm O.openModule U' x hx (r • g - s • g) = 0 := by
      rw [map_sub, map_smul, map_smul, hrs, sub_self]
    obtain ⟨W, hxW, hW, hres⟩ :=
      (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff (F := O.openModule)
        U' x hx _).1 h0
    let W' : Opens U := ⟨Subtype.val ⁻¹' W.1, W.2.preimage continuous_subtype_val⟩
    have hV : Subtype.val '' W'.1 ⊆ W.1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have e1 : O.openModule.res U' W hW (r • g) = r • O.openModule.res U' W hW g := map_smul _ _ _
    have e2 : O.openModule.res U' W hW (s • g) = s • O.openModule.res U' W hW g := map_smul _ _ _
    have e3 : O.openModule.res U' W hW (r • g) = O.openModule.res U' W hW (s • g) := by
      rw [← sub_eq_zero, ← map_sub]
      exact hres
    have k1 := key W' W hV hW _ r e1
    have k2 := key W' W hV hW _ s e2
    rw [e3, k2] at k1
    have k3 := congrArg (e.hom.app (op W')) k1
    rw [map_smul, map_smul] at k3
    have c : ∀ z, e.hom.app (op W') (e.inv.app (op W') z) = z := fun z =>
      ConcreteCategory.congr_hom (e.inv_hom_id_app (op W')) z
    rw [c] at k3
    exact (inj W' s r ⟨x, hxU⟩ hxW k3).symm
  · intro v
    obtain ⟨V, hxV, a, rfl⟩ : ∃ (V : Opens X) (hx : x ∈ V) (a : O.openModule.obj V),
        HA.openGerm O.openModule V x hx a = v := by
      obtain ⟨V, hV, a, e⟩ :=
        ImplicitAtlas.Full.DR.DualSheaf.germ_exists O.openModule ({x} : Set X) v
      exact ⟨V, hV rfl, a, e⟩
    let W : Opens X := V ⊓ U'
    let W' : Opens U := ⟨Subtype.val ⁻¹' W.1, W.2.preimage continuous_subtype_val⟩
    have hxW' : (⟨x, hxU⟩ : U) ∈ W' := ⟨hxV, hx⟩
    have hV : Subtype.val '' W'.1 ⊆ W.1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    let aW := O.openModule.res V W inf_le_left a
    let c : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W' :=
      e.hom.app (op W') (HA.restrictOpenSection O.openModule U W' W hV aW)
    let r : R := ImplicitAtlas.Full.DR.DualSheaf.cval (ModuleCat.of R R) W' ⟨x, hxU⟩ hxW' c
    have hlc := ImplicitAtlas.Full.DR.DualSheaf.cval_locallyConstant (ModuleCat.of R R) W' c
    obtain ⟨N0, hN0, hxN0, hconst⟩ := (IsLocallyConstant.iff_exists_open _).mp hlc ⟨⟨x, hxU⟩, hxW'⟩
    let N : Opens U := ⟨Subtype.val '' N0, W'.2.isOpenMap_subtype_val _ hN0⟩
    have hN : N ≤ W' := by
      rintro _ ⟨z, _, rfl⟩
      exact z.2
    have hxN : (⟨x, hxU⟩ : U) ∈ N := ⟨⟨⟨x, hxU⟩, hxW'⟩, hxN0, rfl⟩
    have hc : (HA.constantOpen (X := U) (ModuleCat.of R R)).res W' N hN c =
        r • (HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ N le_top one := by
      apply ImplicitAtlas.Full.DR.DualSheaf.c_ext
      intro w hw
      have c1 : ImplicitAtlas.Full.DR.DualSheaf.cval (ModuleCat.of R R) N w hw
          ((HA.constantOpen (X := U) (ModuleCat.of R R)).res ⊤ N le_top one) = (1 : R) :=
        ImplicitAtlas.Full.DR.DualSheaf.cval_toConstant (ModuleCat.of R R) ⊤ w trivial (1 : R)
      rw [ImplicitAtlas.Full.DR.DualSheaf.cval_res, map_smul, c1]
      obtain ⟨z, hz, rfl⟩ := hw
      exact (hconst z hz).trans (mul_one r).symm
    let V' : Opens X := ImplicitAtlas.Full.DR.DualSheaf.img U N
    have hV' : V' ≤ W := by
      rintro _ ⟨z, hz, rfl⟩
      exact hV ⟨z, hN hz, rfl⟩
    have hVU' : V' ≤ U' := hV'.trans inf_le_right
    have hNV : Subtype.val '' N.1 ⊆ V'.1 := subset_rfl
    have lhs : HA.restrictOpenSection O.openModule U N V' hNV
        (O.openModule.res W V' hV' aW) = e.inv.app (op N)
          ((HA.constantOpen (X := U) (ModuleCat.of R R)).res W' N hN c) := by
      have h1 := ConcreteCategory.congr_hom (HA.restrictOpenSection_representative O.openModule U N
        hV' hNV) aW
      have h2 := ConcreteCategory.congr_hom (HA.restrictOpenSection_res O.openModule U
        hN W hV) aW
      refine h1.trans (h2.symm.trans ?_)
      have h3 := ConcreteCategory.congr_hom (e.hom.naturality (homOfLE hN).op)
        (HA.restrictOpenSection O.openModule U W' W hV aW)
      have c' : ∀ z, e.inv.app (op N) (e.hom.app (op N) z) = z := fun z =>
        ConcreteCategory.congr_hom (e.hom_inv_id_app (op N)) z
      refine (c' _).symm.trans ?_
      exact congrArg _ h3
    have rhs := key N V' hNV hVU' (r • O.openModule.res U' V' hVU' g) r rfl
    have heq : O.openModule.res W V' hV' aW = r • O.openModule.res U' V' hVU' g := by
      apply (ImplicitAtlas.Full.DR.DualSheaf.inverseOpenSection_bijective O.sheaf U N).1
      change HA.restrictOpenSection O.openModule U N V' hNV _ =
        HA.restrictOpenSection O.openModule U N V' hNV _
      rw [lhs, rhs, hc, map_smul]
    have hxV' : x ∈ V' := ⟨⟨x, hxU⟩, hxN, rfl⟩
    refine ⟨r, ?_⟩
    change r • HA.openGerm O.openModule U' x hx g = HA.openGerm O.openModule V x hxV a
    have g1 : HA.openGerm O.openModule V x hxV a = HA.openGerm O.openModule W x ⟨hxV, hx⟩ aW :=
      (HA.openGerm_res O.openModule inf_le_left x ⟨hxV, hx⟩ a).symm
    have g2 : HA.openGerm O.openModule W x ⟨hxV, hx⟩ aW =
        HA.openGerm O.openModule V' x hxV' (O.openModule.res W V' hV' aW) :=
      (HA.openGerm_res O.openModule hV' x hxV' aW).symm
    rw [g1, g2, heq, map_smul]
    exact congrArg (r • ·) (HA.openGerm_res O.openModule hVU' x hxV' g).symm

theorem fiber_rank (O : GA.OrientationSystem X R) (y : X) : Nonempty (R ≃ₗ[R] O.fiber y) := by
  obtain ⟨U, hy, g, hg⟩ := local_basis O y
  exact ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _
    (HA.openGerm O.openModule U y hy g)) (hg y hy)⟩

/-- Generating germs of a section form an open set. -/
theorem gen_nhds (O : GA.OrientationSystem X R) (V : Opens X) (a : O.openModule.obj V)
    (y : X) (hy : y ∈ V) (hgen : Gen (R := R) (HA.openGerm O.openModule V y hy a)) :
    ∃ (W : Opens X) (_ : y ∈ W) (hW : W ≤ V), ∀ (x : X) (hx : x ∈ W),
      Gen (R := R) (HA.openGerm O.openModule V x (hW hx) a) := by
  obtain ⟨U, hyU, g, hg⟩ := local_basis O y
  obtain ⟨r, hr⟩ := (hg y hyU).2 (HA.openGerm O.openModule V y hy a)
  change r • HA.openGerm O.openModule U y hyU g = _ at hr
  obtain ⟨t, ht⟩ := hgen (HA.openGerm O.openModule U y hyU g)
  have htr : t * r = 1 := by
    refine (hg y hyU).1 ?_
    change (t * r) • HA.openGerm O.openModule U y hyU g =
      (1 : R) • HA.openGerm O.openModule U y hyU g
    rw [mul_smul, hr, ht, one_smul]
  let V0 : Opens X := V ⊓ U
  have hyV0 : y ∈ V0 := ⟨hy, hyU⟩
  have h0 : HA.openGerm O.openModule V0 y hyV0
      (O.openModule.res V V0 inf_le_left a - r • O.openModule.res U V0 inf_le_right g) = 0 := by
    rw [map_sub, map_smul, HA.openGerm_res, HA.openGerm_res, hr, sub_self]
  obtain ⟨W, hyW, hW, hres⟩ :=
    (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff (F := O.openModule)
      V0 y hyV0 _).1 h0
  refine ⟨W, hyW, hW.trans inf_le_left, fun x hx => ?_⟩
  have hxV0 : x ∈ V0 := hW hx
  have h1 : HA.openGerm O.openModule V0 x hxV0
      (O.openModule.res V V0 inf_le_left a - r • O.openModule.res U V0 inf_le_right g) = 0 := by
    rw [← HA.openGerm_res O.openModule hW x hx, hres, map_zero]
  rw [map_sub, map_smul, HA.openGerm_res, HA.openGerm_res, sub_eq_zero] at h1
  intro b
  obtain ⟨s, hs⟩ := (hg x hxV0.2).2 b
  change s • HA.openGerm O.openModule U x hxV0.2 g = b at hs
  refine ⟨s * t, ?_⟩
  rw [h1, ← mul_smul, mul_assoc, htr, mul_one, hs]

theorem valueAt_germ (O : GA.OrientationSystem X R) (B : Set X) (K : KSet X) (x : X)
    (hx : x ∈ K.1) (V : Opens X) (hKV : K.1 ⊆ V.1) (a : (vanishingOpen O B).obj V) :
    valueAt O B K x hx
        (ImplicitAtlas.Full.DR.DualSheaf.germι (vanishingOpen O B) K.1 V hKV a) =
      HA.openGerm O.openModule V x (hKV hx) a.val := by
  have e1 := ConcreteCategory.congr_hom (HA.aroundRes_ι (vanishingOpen O B)
    (show ({x} : Set X) ⊆ K.1 from Set.singleton_subset_iff.mpr hx) (op ⟨V, hKV⟩)) a
  have e2 := ConcreteCategory.congr_hom (HA.aroundStalkMap_ι (vanishingIncl O B) {x}
    (op ⟨V, Set.singleton_subset_iff.mpr (hKV hx)⟩)) a
  exact (congrArg (HA.aroundStalkMap (vanishingIncl O B) {x}) e1).trans e2

/-! ## Virtual complexes of an orientable atlas at points -/

section Atlas
variable [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (B : GA.Atlas X ι d) (h : GA.UnitsAt B.lab R)

/-- Existence of compatible orientation data. -/
theorem orient_data (h : GA.UnitsAt B.lab R) (hlo : GA.LocallyOrientable B) :
    ∃ (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification B R O),
      GA.CompatibleIdentification B R O e ∧ Nonempty (GA.NormalProductLaws B R) := by
  obtain ⟨O, e, he⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists ι X d B R h hlo
  exact ⟨O, e, he, ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
    ι X d B R⟩⟩

theorem boundary_closed : IsClosed B.boundary :=
  (B.charts.bd_closed ∅).preimage B.base.continuous

theorem rel_boundary (hlo : GA.LocallyOrientable B) (y : X) (hy : y ∈ B.boundary) :
    Subsingleton (((virtualRel B R h).obj ⟨{y}, isCompact_singleton⟩).homology 0) := by
  obtain ⟨O, e, he, ⟨u⟩⟩ := orient_data B h hlo
  obtain ⟨⟨j, hj, -⟩, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.atlas_identification B R h O hlo u e he
  refine ⟨fun a b => (hj.1 ⟨{y}, isCompact_singleton⟩).1 ?_⟩
  have hz : ∀ s : (orientationSections O B.boundary).obj ⟨{y}, isCompact_singleton⟩, s = 0 :=
    fun s => ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.vanishing_stalk_zero
      O B.boundary y hy s
  rw [hz (zerothMap j _ a), hz (zerothMap j _ b)]

theorem rel_interior (hlo : GA.LocallyOrientable B) (y : X) (hy : y ∉ B.boundary) :
    Nonempty (R ≃ₗ[R] (((virtualRel B R h).obj ⟨{y}, isCompact_singleton⟩).homology 0)) := by
  obtain ⟨O, e, he, ⟨u⟩⟩ := orient_data B h hlo
  obtain ⟨⟨j, hj, -⟩, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.atlas_identification B R h O hlo u e he
  have e1 := LinearEquiv.ofBijective (zerothMap j ⟨{y}, isCompact_singleton⟩).hom
    (hj.1 ⟨{y}, isCompact_singleton⟩)
  have r1 : (orientationSections O B.boundary).res ⟨{y}, isCompact_singleton⟩
      ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.mpr rfl) = 𝟙 _ :=
    (orientationSections O B.boundary).res_id _
  have e2 : Function.Bijective (valueAt O B.boundary ⟨{y}, isCompact_singleton⟩ y rfl).hom := by
    unfold valueAt
    rw [r1, Category.id_comp]
    exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.vanishing_stalk_bijective
      R O B.boundary (boundary_closed B) y hy
  obtain ⟨e3⟩ := fiber_rank O y
  exact ⟨e3.trans ((LinearEquiv.ofBijective _ e2).symm.trans e1.symm)⟩

/-- The absolute identification with the orientation complex. -/
theorem abs_ident (h : GA.UnitsAt B.lab R) (hlo : GA.LocallyOrientable B) :
    ∃ (O : GA.OrientationSystem X R)
      (j : HA.KArrow (HA.degreeZero (virtualAbs B R h)) (orientationComplex O ∅)),
      ZerothIso j := by
  obtain ⟨O, e, he, ⟨u⟩⟩ := orient_data B h hlo
  obtain ⟨-, j, hj, -⟩ :=
    ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved X ι d B R h O hlo u e he
  exact ⟨O, j, hj.1⟩

theorem abs_point (hlo : GA.LocallyOrientable B) (y : X) :
    Nonempty (R ≃ₗ[R] (((virtualAbs B R h).obj ⟨{y}, isCompact_singleton⟩).homology 0)) := by
  obtain ⟨O, j, hj⟩ := abs_ident B h hlo
  have e1 := LinearEquiv.ofBijective (zerothMap j ⟨{y}, isCompact_singleton⟩).hom
    (hj ⟨{y}, isCompact_singleton⟩)
  have e2 := LinearEquiv.ofBijective _
    (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.valueAt_bijective O y)
  obtain ⟨e3⟩ := fiber_rank O y
  exact ⟨e3.trans (e2.symm.trans e1.symm)⟩

/-- Generators of the absolute complex at a point stay generators nearby. -/
theorem abs_gen_nhds (hlo : GA.LocallyOrientable B) (K : KSet X) (y : X) (hy : y ∈ K.1)
    (z : ((virtualAbs B R h).obj K).homology 0)
    (hgen : Gen (R := R) (HomologicalComplex.homologyMap
      ((virtualAbs B R h).res K ⟨{y}, isCompact_singleton⟩ (Set.singleton_subset_iff.mpr hy)) 0
      z)) :
    ∃ (W : Opens X) (_ : y ∈ W), ∀ (x : X) (_ : x ∈ W) (hxK : x ∈ K.1),
      Gen (R := R) (HomologicalComplex.homologyMap
        ((virtualAbs B R h).res K ⟨{x}, isCompact_singleton⟩ (Set.singleton_subset_iff.mpr hxK))
        0 z) := by
  obtain ⟨O, j, hj⟩ := abs_ident B h hlo
  let s := zerothMap j K z
  -- the value of `s` at a point computes the restricted class
  have value : ∀ (x : X) (hx : x ∈ K.1),
      (Gen (R := R) (HomologicalComplex.homologyMap
        ((virtualAbs B R h).res K ⟨{x}, isCompact_singleton⟩ (Set.singleton_subset_iff.mpr hx))
        0 z) ↔ Gen (R := R) (valueAt O ∅ K x hx s)) := by
    intro x hx
    let pt : KSet X := ⟨{x}, isCompact_singleton⟩
    have hsub : pt.1 ⊆ K.1 := Set.singleton_subset_iff.mpr hx
    have nat : zerothMap j pt (HomologicalComplex.homologyMap ((virtualAbs B R h).res K pt hsub)
        0 z) = (orientationSections O ∅).res K pt hsub s :=
      ConcreteCategory.congr_hom
        (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.zerothMap_res j K pt hsub) z
    have v1 : valueAt O ∅ pt x rfl ((orientationSections O ∅).res K pt hsub s) =
        valueAt O ∅ K x hx s := by
      have r1 : (orientationSections O ∅).res pt pt (Set.singleton_subset_iff.mpr rfl) = 𝟙 _ :=
        (orientationSections O ∅).res_id _
      unfold valueAt
      rw [r1, Category.id_comp]
      rfl
    have e1 := LinearEquiv.ofBijective (zerothMap j pt).hom (hj pt)
    have e2 := ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.valueAt_bijective O x
    let f : (((virtualAbs B R h).obj pt).homology 0) →ₗ[R] O.fiber x :=
      (valueAt O ∅ pt x rfl).hom ∘ₗ (zerothMap j pt).hom
    have hf : Function.Bijective f := e2.comp (hj pt)
    have hfz : f (HomologicalComplex.homologyMap ((virtualAbs B R h).res K pt hsub) 0 z) =
        valueAt O ∅ K x hx s :=
      (congrArg (valueAt O ∅ pt x rfl) nat).trans v1
    constructor
    · intro g
      rw [← hfz]
      exact gen_map f hf.2 g
    · intro g
      rw [← hfz] at g
      exact gen_of_map f hf.1 g
  obtain ⟨V, hKV, a, ha⟩ :=
    ImplicitAtlas.Full.DR.DualSheaf.germ_exists (vanishingOpen O ∅) K.1 s
  have vg : ∀ (x : X) (hx : x ∈ K.1),
      valueAt O ∅ K x hx s = HA.openGerm O.openModule V x (hKV hx) a.val := by
    intro x hx
    rw [← ha]
    exact valueAt_germ O ∅ K x hx V hKV a
  have gy := (value y hy).1 hgen
  rw [vg y hy] at gy
  obtain ⟨W, hyW, hW, hW'⟩ := gen_nhds O V a.val y (hKV hy) gy
  refine ⟨W, hyW, fun x hxW hxK => (value x hxK).2 ?_⟩
  rw [vg x hxK]
  exact hW' x hxW

end Atlas

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end

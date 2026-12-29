import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Main
import ImplicitAtlas.Specs.Full.FA.AugCornerTransport

/-!
# The orientation data of an atlas with a reference

An atlas `P` identified by `h` with a subatlas of `pA` over a homeomorphism `g` of the base
spaces inherits an integral identification of orientation lines and local orientability, and the
reference values are read in any identification over another coefficient ring.  The
construction is that of `AugConeScalar.Transport` for an arbitrary atlas instead of the atlas of
a closed stratum.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom heq_pointMap)
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_unique)
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open scoped TensorProduct Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

/-- Injectivity of `R ⊗ f` for an additive equivalence `f`, for any integral structures. -/
theorem tmul_of_addEquiv {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    {mM : Module ℤ M} {mN : Module ℤ N} (f : M ≃+ N) {a b : R} {v w : M}
    (h : a ⊗ₜ[ℤ] f v = b ⊗ₜ[ℤ] f w) : a ⊗ₜ[ℤ] v = b ⊗ₜ[ℤ] w := by
  obtain rfl : mM = AddCommGroup.toIntModule M :=
    Module.ext' _ _ fun n m => int_smul_eq_zsmul mM n m
  obtain rfl : mN = AddCommGroup.toIntModule N :=
    Module.ext' _ _ fun n m => int_smul_eq_zsmul mN n m
  apply (TensorProduct.congr (LinearEquiv.refl ℤ R) f.toIntLinearEquiv).injective
  exact h

section Transport

variable {X Z μ κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] [DecidableEq μ] [Fintype μ] [DecidableEq κ] {d d' : ℤ}
  (P : GA.Atlas X μ d) (pA : GA.Atlas Z κ d') (f : μ → κ) (g : X ≃ₜ Z)
  (hc : ∀ I : Finset μ, P.charts.space I ≃ₜ pA.charts.space (I.image f))
  (hr : IsRestriction P.toPre pA.toPre f (fun x z => z = g x) hc)
  (hdim : d = d')

include hr

def ridx : μ ≃ ↥(Set.range f) := Equiv.ofInjective f hr.1

theorem upS (I : Finset μ) :
    GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr)) = I.image f := by
  ext b
  rw [GA.mem_upSet]
  constructor
  · rintro ⟨hb, h⟩
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2 ⟨a, ha, congrArg Subtype.val he⟩
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact ⟨⟨a, rfl⟩, Finset.mem_image.2 ⟨a, ha, rfl⟩⟩

theorem base_heq (x : X) : HEq (hc ∅ (P.base x)) (pA.base (g x)) :=
  hr.2.2.2.2.2.2.2.2.2.2 x (g x) rfl

theorem sub : GA.IsSubatlas pA (Set.range f) := by
  intro z
  obtain ⟨x, rfl⟩ := g.surjective z
  obtain ⟨I, y, hy, hf⟩ := P.covering x
  refine ⟨I.image f, ?_, hc I y, (hr.2.2.2.2.2.1 I y).1 hy, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_subset_range _ _
  · exact footEmpty pA (Finset.image_empty f) _ _ (base_heq P pA f g hc hr x) _
      ((hr.2.2.2.2.2.2.2.1 ∅ I y (P.base x)).1 hf)

theorem hv' : GA.RestrictionValid pA (Set.range f) :=
  GA.restrictionValid_of_isSubatlas pA (sub P pA f g hc hr)

/-- The charts of `P` in the restriction of `pA`. -/
def hh (I : Finset μ) : P.charts.space I ≃ₜ
    (pA.restrict (Set.range f) (hv' P pA f g hc hr)).charts.space
      (I.image (ridx P pA f g hc hr)) :=
  (hc I).trans (castSp pA (upS P pA f g hc hr I).symm)

theorem isR : IsRestriction P.toPre
    (pA.restrict (Set.range f) (hv' P pA f g hc hr)).toPre (ridx P pA f g hc hr)
    (fun x y => y = g x) (hh P pA f g hc hr) := by
  have hr' := hr
  obtain ⟨_, hlab, hact, hcoord, hfoot, hreg, hbd, hF, _, _, _⟩ := hr'
  refine ⟨(ridx P pA f g hc hr).injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact hlab a
  · intro I c c' hcc y
    have e := upS P pA f g hc hr I
    let c'' : GA.Gamma pA.lab (I.image f) :=
      fun b => GA.gammaUp c' ⟨b.1, e.symm ▸ b.2⟩
    have h'' : ∀ a : ↥I, HEq (c'' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (c a) :=
      fun a => hcc a
    have h1 := hact I c c'' h'' y
    change castSp pA e.symm (hc I (P.charts.act I c y)) =
      pA.charts.act (GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr)))
        (GA.gammaUp c') (castSp pA e.symm (hc I y))
    refine (congrArg (castSp pA e.symm) h1).trans ?_
    exact castSp_act pA e.symm c'' (GA.gammaUp c') (fun _ _ _ => rfl) _
  · intro I a y
    have e := upS P pA f g hc hr I
    have hm : f a.1 ∈ I.image f := Finset.mem_image_of_mem f a.2
    exact (castSp_coord pA e.symm (f a.1) hm (e.symm ▸ hm) (hc I y)).trans
      (hcoord I a y)
  · intro I J hIJ y
    change y ∈ P.charts.foot I J ↔
      castSp pA (upS P pA f g hc hr I).symm (hc I y) ∈ pA.charts.foot
        (GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr)))
        (GA.upSet (Set.range f) (J.image (ridx P pA f g hc hr)))
    rw [castSp_foot pA (upS P pA f g hc hr I).symm (upS P pA f g hc hr J).symm]
    exact hfoot I J hIJ y
  · intro I y
    change y ∈ P.charts.reg I ↔
      castSp pA (upS P pA f g hc hr I).symm (hc I y) ∈
        pA.charts.reg (GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr)))
    rw [castSp_reg pA (upS P pA f g hc hr I).symm]
    exact hreg I y
  · intro I y
    change y ∈ P.charts.bd I ↔
      castSp pA (upS P pA f g hc hr I).symm (hc I y) ∈
        pA.charts.bd (GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr)))
    rw [castSp_bd pA (upS P pA f g hc hr I).symm]
    exact hbd I y
  · intro I J y x
    refine (hF I J y x).trans ?_
    refine Iff.trans ?_ (GA.foot_restrict_iff pA.transitions _ _ _ _).symm
    exact (castSp_Foot pA (upS P pA f g hc hr I).symm (upS P pA f g hc hr J).symm
      (hc J y) (hc I x)).symm
  · exact fun x => ⟨g x, rfl⟩
  · exact fun y => ⟨g.symm y, (g.apply_symm_apply y).symm⟩
  · intro x y hy
    subst hy
    change HEq (castSp pA (upS P pA f g hc hr ∅).symm (hc ∅ (P.base x))) (pA.base (g x))
    exact (castSp_heq pA _ _).trans (base_heq P pA f g hc hr x)

include hdim

/-- The identification of `pA` transported to `P`. -/
def ec (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) :
    GA.OrientationIdentification P ℤ (pullbackOrientation g O) :=
  pullbackIdentification (isR P pA f g hc hr) hdim O
    (ImplicitAtlas.Full.VA.restrictFrames pA (Set.range f) (hv' P pA f g hc hr) ℤ O e)

theorem compatible_ec (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (he : GA.CompatibleIdentification pA ℤ O e) :
    GA.CompatibleIdentification P ℤ (pullbackOrientation g O)
      (ec P pA f g hc hr hdim O e) :=
  compatible_pullback (isR P pA f g hc hr) hdim O _
    (ImplicitAtlas.Full.GA.UniversalIdent.compatible_restrict (hv' P pA f g hc hr) O e he)

theorem locallyOrientable_ref (hlo : GA.LocallyOrientable pA) : GA.LocallyOrientable P :=
  (GA.locallyOrientableOver_int_iff _).1
    (locallyOrientable_pullback (isR P pA f g hc hr) hdim
      ((GA.locallyOrientableOver_int_iff _).2
        (ImplicitAtlas.Full.GA.UniversalIdent.locallyOrientable_restrict
          (hv' P pA f g hc hr) hlo)))

omit hdim

/-! ### The comparison of values -/

def psiE (I : Finset μ) : C(GA.E P.lab I,
    GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr)))) :=
  (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx P pA f g hc hr))).comp
    ⟨phi (isR P pA f g hc hr) (memI I), (phi (isR P pA f g hc hr) (memI I)).continuous⟩

theorem psiE_coord (I : Finset μ) (w : GA.E P.lab I) (a : ↥I)
    (hm : f a.1 ∈ GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr))) :
    HEq (psiE P pA f g hc hr I w ⟨f a.1, hm⟩) (w a) :=
  phi_heq (isR P pA f g hc hr) (memI I) w a

theorem psiE_mapsTo (I : Finset μ) :
    Set.MapsTo (psiE P pA f g hc hr I) {0}ᶜ {0}ᶜ := by
  intro w hw
  refine ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _ ?_
  intro h
  apply hw
  have h0 := Set.mem_singleton_iff.mp h
  rw [← phi_zero (isR P pA f g hc hr) (memI I)] at h0
  exact Set.mem_singleton_iff.mpr ((phi (isR P pA f g hc hr) (memI I)).injective h0)

theorem obs_heq (I : Finset μ) (φ : C(GA.E P.lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hE : GA.dimE P.lab I = GA.dimE pA.lab (I.image f))
    (ℓ : GA.ObsLine P.lab I ℤ) :
    HEq (ImplicitAtlas.Full.VA.obsReindex pA.lab (Set.range f) (I.image (ridx P pA f g hc hr)) ℤ
        (obsEq (R := ℤ) (isR P pA f g hc hr) (memI I) ℓ))
      ((obsLineMap φ hφ hE).hom ℓ) := by
  set hr1 := isR P pA f g hc hr with hhr1
  have h2 : HEq ((obsLineMap φ hφ hE).hom ℓ)
      (HA.pointMap ℤ (0 : GA.E P.lab I) (0 : GA.E pA.lab (I.image f))
        (GA.dimE P.lab I) φ hφ ℓ) :=
    heq_eqToHom _ _
  have hmphi : Set.MapsTo (⟨phi hr1 (memI I), (phi hr1 (memI I)).continuous⟩ :
      C(GA.E P.lab I,
        GA.E (pA.restrict (Set.range f) (hv' P pA f g hc hr)).lab
          (I.image (ridx P pA f g hc hr)))) {0}ᶜ {0}ᶜ :=
    mapsTo_homeo _ _ _ (phi_zero hr1 (memI I))
  have h3 := ImplicitAtlas.Full.GA.UniversalIdent.rho_heq (A := pA)
    (S := Set.range f) (R := ℤ) (I.image (ridx P pA f g hc hr)) (obsEq (R := ℤ) hr1 (memI I) ℓ)
  have h4 : HEq (HA.pointMap ℤ
        (0 : GA.E (pA.lab.restrict (Set.range f)) (I.image (ridx P pA f g hc hr)))
        (0 : GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr))))
        (GA.dimE (pA.lab.restrict (Set.range f)) (I.image (ridx P pA f g hc hr)))
        (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx P pA f g hc hr)))
        (ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _)
        (obsEq (R := ℤ) hr1 (memI I) ℓ))
      (HA.pointMap ℤ
        (0 : GA.E (pA.lab.restrict (Set.range f)) (I.image (ridx P pA f g hc hr)))
        (0 : GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr))))
        (GA.dimE P.lab I)
        (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx P pA f g hc hr)))
        (ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _)
        (HA.pointMap ℤ (0 : GA.E P.lab I)
          (0 : GA.E (pA.restrict (Set.range f) (hv' P pA f g hc hr)).lab
            (I.image (ridx P pA f g hc hr)))
          (GA.dimE P.lab I)
          ⟨phi hr1 (memI I), (phi hr1 (memI I)).continuous⟩ hmphi ℓ)) :=
    heq_pointMap rfl rfl _ _ _ (dim_eq hr1 (memI I)).symm (obsEq_heq hr1 (memI I) ℓ)
  have h5 := (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp (R := ℤ)
    (0 : GA.E P.lab I)
    (0 : GA.E (pA.lab.restrict (Set.range f)) (I.image (ridx P pA f g hc hr)))
    (0 : GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx P pA f g hc hr))))
    (GA.dimE P.lab I)
    ⟨phi hr1 (memI I), (phi hr1 (memI I)).continuous⟩
    (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx P pA f g hc hr)))
    hmphi (ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _) ℓ).symm
  have h6 := pointMap_E_heq pA (upS P pA f g hc hr I) (0 : GA.E P.lab I)
    (GA.dimE P.lab I)
    (psiE P pA f g hc hr I) φ
    (fun w b hb hb' => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb'
      exact (psiE_coord P pA f g hc hr I w ⟨a, ha⟩ hb).trans (hφ0 w ⟨a, ha⟩).symm)
    (psiE_mapsTo P pA f g hc hr I) hφ ℓ
  exact h3.trans (h4.trans ((heq_of_eq h5).trans (h6.trans h2.symm)))

include hdim

/-- The value of `e` at the transported point, along `φ`. -/
theorem lhs_heq (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (I : Finset μ) (x : X) (y : P.Regular I)
    (hf : GA.Foot P.transitions ∅ I y.val (P.base x))
    (y' : pA.Regular (I.image f)) (hy' : y'.val = hc I y.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base (g x)))
    (φ : C(GA.E P.lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hE : GA.dimE P.lab I = GA.dimE pA.lab (I.image f))
    (v : (pullbackOrientation g O).fiber x) (ℓ : GA.ObsLine P.lab I ℤ) :
    HEq (e (I.image f) (g x) y' hf' (pullbackFiber g O x v) ((obsLineMap φ hφ hE).hom ℓ))
      (chartEq (R := ℤ) (isR P pA f g hc hr) hdim I y
        (ec P pA f g hc hr hdim O e I x y hf v ℓ)) := by
  set hr1 := isR P pA f g hc hr with hhr1
  have h1 := chartEq_pullbackIdentification hr1 hdim O
    (ImplicitAtlas.Full.VA.restrictFrames pA (Set.range f) (hv' P pA f g hc hr) ℤ O e)
    I x y hf v ℓ
  unfold ec
  rw [ImplicitAtlas.Full.GA.UniversalIdent.frames_apply] at h1
  refine HEq.trans ?_ (heq_of_eq h1).symm
  refine HEq.symm (HEq.trans (ImplicitAtlas.Full.GA.UniversalIdent.kap_symm_heq
    (hv' P pA f g hc hr) _ _ _) ?_)
  refine ident_heq pA O e (g x) _ (upS P pA f g hc hr I)
    _ y' ?_ _ hf' _ _ (obs_heq P pA f g hc hr I φ hφ0 hφ hE ℓ)
  rw [hy']
  exact castSp_heq pA _ _

theorem interior_value (O : GA.OrientationSystem Z ℤ)
    (e : GA.OrientationIdentification pA ℤ O)
    (I : Finset μ) (x : X) (y : P.Regular I)
    (hf : GA.Foot P.transitions ∅ I y.val (P.base x))
    (y' : pA.Regular (I.image f)) (hy' : y'.val = hc I y.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base (g x)))
    (hb : y.val ∉ P.charts.bd I) (hb' : y'.val ∉ pA.charts.bd (I.image f))
    (φ : C(GA.E P.lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hE : GA.dimE P.lab I = GA.dimE pA.lab (I.image f))
    (χ : C(P.Regular I, pA.Regular (I.image f)))
    (hχ0 : ∀ z, (χ z).val = hc I z.val) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hn : GA.regDim P I = GA.regDim pA (I.image f))
    (v : (pullbackOrientation g O).fiber x) (ℓ : GA.ObsLine P.lab I ℤ) :
    e (I.image f) (g x) y' hf' (pullbackFiber g O x v) ((obsLineMap φ hφ hE).hom ℓ) =
      (interiorLineMap _ _ χ hχ hb hb' hn).hom
        (ec P pA f g hc hr hdim O e I x y hf v ℓ) := by
  apply eq_of_heq
  refine (lhs_heq P pA f g hc hr hdim O e I x y hf y' hy' hf' φ hφ0 hφ hE v ℓ).trans ?_
  set u := ec P pA f g hc hr hdim O e I x y hf v ℓ with hu
  set hr1 := isR P pA f g hc hr with hhr1
  have hR : HEq ((interiorLineMap _ _ χ hχ hb hb' hn).hom u)
      (HA.pointMap ℤ y y' (GA.regDim P I) χ hχ
        ((eqToHom (GA.chartLine_of_not_bd P I y hb ℤ)).hom u)) :=
    (heq_eqToHom _ _).trans (heq_eqToHom _ _)
  refine (chartEq_heq_int hr1 hdim I y hb u).trans (HEq.trans ?_ hR.symm)
  exact reg_heq pA (upS P pA f g hc hr I)
    ⟨chi hr1 I, (chi hr1 I).continuous⟩ χ
    (fun z => by
      rw [hχ0 z]
      exact castSp_heq pA _ _)
    y (chi hr1 I y) y' (by
      rw [hy']
      exact castSp_heq pA _ _) _ (mapsTo_homeo _ _ _ rfl) hχ _

/-- A reference value is read by any identification over `R` which is obtained from the
transported integral identification by change of coefficients. -/
theorem refValue_read (O : GA.OrientationSystem Z ℤ)
    (e : GA.OrientationIdentification pA ℤ O)
    (he : GA.CompatibleIdentification pA ℤ O e)
    (R : Type) [CommRing R] (O' : GA.OrientationSystem X R)
    (e' : GA.OrientationIdentification P R O')
    (he' : GA.CompatibleIdentification P R O' e')
    (m : ∀ I : Finset μ, C(P.charts.space I, pA.charts.space (I.image f)))
    (hm : ∀ I y, m I y = hc I y)
    (x : X) (I : Finset μ) (y : P.Regular I)
    (hf : GA.Foot P.transitions ∅ I y.val (P.base x)) (hy : y.val ∉ P.charts.bd I)
    (v : (pullbackOrientation g O).fiber x) (r : R) (sx : R ⊗[ℤ] ↥(O.fiber (g x)))
    (hsx : sx = r ⊗ₜ[ℤ] pullbackFiber g O x v)
    (w : GA.ObsLine P.lab I R) (c : GA.interiorLine P I y R)
    (h : RefValue P R pA O e f m (g x) sx I y hy w c) :
    (eqToHom (GA.chartLine_of_not_bd P I y hy R)).hom
      (e' I x y hf (thetaX P R (pullbackOrientation g O) (ec P pA f g hc hr hdim O e) O' e' x
        (r ⊗ₜ[ℤ] v)) w) = c := by
  obtain ⟨g1, r1, hsx1, y', hy'v, hf', hy', φ, hφ0, hφ, hd, χ, hχ0, hχ, hn, wz, cz, cR,
    h1, h2, h3, h4⟩ := h
  obtain ⟨v1, rfl⟩ : ∃ v1, pullbackFiber g O x v1 = g1 :=
    ⟨(pullbackFiber g O x).symm g1, (pullbackFiber g O x).apply_symm_apply g1⟩
  have hv : r ⊗ₜ[ℤ] v = r1 ⊗ₜ[ℤ] v1 :=
    tmul_of_addEquiv
      { toFun := pullbackFiber g O x
        invFun := (pullbackFiber g O x).symm
        left_inv := fun a => (pullbackFiber g O x).symm_apply_apply a
        right_inv := fun a => (pullbackFiber g O x).apply_symm_apply a
        map_add' := fun a b => map_add (pullbackFiber g O x) a b }
      (hsx.symm.trans hsx1)
  have hy'h : y'.val = hc I y.val := hy'v.trans (hm I y.val)
  have hχ1 : ∀ z, (χ z).val = hc I z.val := fun z => (hχ0 z).trans (hm I z.val)
  have hreg : ∀ z : P.charts.space I, z ∈ P.charts.reg I ↔ hc I z ∈ pA.charts.reg (I.image f) :=
    fun z => hr.2.2.2.2.2.1 I z
  have hχeq : ⇑χ = ⇑((hc I).subtype (p := fun z => z ∈ P.charts.reg I)
      (q := fun z => z ∈ pA.charts.reg (I.image f)) hreg) :=
    funext fun z => Subtype.ext (hχ1 z)
  have hχo : Topology.IsOpenEmbedding χ := by
    rw [hχeq]
    exact (Homeomorph.isOpenEmbedding _)
  have hχy : χ y = y' := Subtype.ext ((hχ1 y).trans hy'h.symm)
  have hcz : cz = ec P pA f g hc hr hdim O e I x y hf v1 wz := by
    apply interiorLineMap_injective P pA χ hχ hy hy' hn hχo hχy
    refine h1.trans ?_
    exact interior_value P pA f g hc hr hdim O e I x y hf y' hy'h hf' hy hy' φ hφ0 hφ hd χ
      hχ1 hχ hn v1 wz
  have hbc := bc_spec ℤ R P I y (ec P pA f g hc hr hdim O e I x y hf v1) wz w h2
  rw [hcz] at h3
  rw [hv, e_thetaX P R (pullbackOrientation g O) (ec P pA f g hc hr hdim O e) O' e'
    (compatible_ec P pA f g hc hr hdim O e he) he' x I y hf, bcLin_tmul]
  refine Eq.trans ?_ h4.symm
  change (eqToHom (GA.chartLine_of_not_bd P I y hy R)).hom
    (r1 • (bc ℤ R P I y (ec P pA f g hc hr hdim O e I x y hf v1) w)) = r1 • cR
  rw [map_smul]
  exact congrArg (fun z => r1 • z) (chg_unique ℤ R _ _ _ _ _ (hbc.2 hy) h3)

end Transport

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Main
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification.Restrict
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry
import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Specs.Full.FA.PullbackIdentification

/-!
Transport of an integral identification of orientation lines from an atlas `pA` on `Z` to the
atlas of the top closed stratum of a stratified atlas `SA` which is a subatlas of `pA`: first
restrict `pA` to the image of the index map, then transport along `Z_{≤ top} ≃ₜ Z`.
-/

open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom heq_pointMap)

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Casting chart spaces along equal index sets -/

section Cast

variable {Z κ : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [DecidableEq κ] {d : ℤ}
  (pA : GA.Atlas Z κ d)

def castSp {J J' : Finset κ} (e : J = J') : pA.charts.space J ≃ₜ pA.charts.space J' := by
  subst e; exact Homeomorph.refl _

theorem castSp_heq {J J' : Finset κ} (e : J = J') (y : pA.charts.space J) :
    HEq (castSp pA e y) y := by
  subst e; rfl

theorem castSp_act {J J' : Finset κ} (e : J = J') (g : GA.Gamma pA.lab J)
    (g' : GA.Gamma pA.lab J') (hg : ∀ (b : κ) (h : b ∈ J) (h' : b ∈ J'), g ⟨b, h⟩ = g' ⟨b, h'⟩)
    (y : pA.charts.space J) :
    castSp pA e (pA.charts.act J g y) = pA.charts.act J' g' (castSp pA e y) := by
  subst e
  have : g = g' := funext fun b => hg b.1 b.2 b.2
  subst this
  rfl

theorem castSp_coord {J J' : Finset κ} (e : J = J') (b : κ) (hb : b ∈ J) (hb' : b ∈ J')
    (y : pA.charts.space J) :
    HEq (pA.charts.coord J' ⟨b, hb'⟩ (castSp pA e y)) (pA.charts.coord J ⟨b, hb⟩ y) := by
  subst e; rfl

theorem castSp_foot {I I' J J' : Finset κ} (eI : I = I') (eJ : J = J') (y : pA.charts.space I) :
    castSp pA eI y ∈ pA.charts.foot I' J' ↔ y ∈ pA.charts.foot I J := by
  subst eI eJ; rfl

theorem castSp_reg {J J' : Finset κ} (e : J = J') (y : pA.charts.space J) :
    castSp pA e y ∈ pA.charts.reg J' ↔ y ∈ pA.charts.reg J := by
  subst e; rfl

theorem castSp_bd {J J' : Finset κ} (e : J = J') (y : pA.charts.space J) :
    castSp pA e y ∈ pA.charts.bd J' ↔ y ∈ pA.charts.bd J := by
  subst e; rfl

theorem castSp_Foot {I I' J J' : Finset κ} (eI : I = I') (eJ : J = J') (y : pA.charts.space J)
    (x : pA.charts.space I) :
    GA.Foot pA.transitions I' J' (castSp pA eJ y) (castSp pA eI x) ↔
      GA.Foot pA.transitions I J y x := by
  subst eI eJ; rfl

theorem footEmpty {J K : Finset κ} (hJ : J = ∅) (u : pA.charts.space J)
    (u' : pA.charts.space ∅) (h : HEq u u') (w : pA.charts.space K)
    (hF : GA.Foot pA.transitions J K w u) : GA.Foot pA.transitions ∅ K w u' := by
  subst hJ
  obtain rfl := eq_of_heq h
  exact hF

theorem exists_phi_aux {μ : Type} (L : GA.Labels.{0, 0} μ) (I : Finset μ) (f : μ → κ)
    {J J' : Finset κ} (hJ : J = J')
    (h : ∃ φ : C(GA.E L I, GA.E pA.lab J),
      (∀ w (a : ↥I) (hm : f a.1 ∈ J), HEq (φ w ⟨f a.1, hm⟩) (w a)) ∧
      Set.MapsTo φ {0}ᶜ {0}ᶜ ∧ GA.dimE L I = GA.dimE pA.lab J) :
    ∃ φ : C(GA.E L I, GA.E pA.lab J'),
      (∀ w (a : ↥I) (hm : f a.1 ∈ J'), HEq (φ w ⟨f a.1, hm⟩) (w a)) ∧
      Set.MapsTo φ {0}ᶜ {0}ᶜ ∧ GA.dimE L I = GA.dimE pA.lab J' := by
  subst hJ
  exact h

theorem ident_heq (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (x : Z) (v : O.fiber x) {J J' : Finset κ} (hJ : J = J') (y : pA.Regular J)
    (y' : pA.Regular J') (hy : HEq y.val y'.val)
    (p : GA.Foot pA.transitions ∅ J y.val (pA.base x))
    (p' : GA.Foot pA.transitions ∅ J' y'.val (pA.base x))
    (ℓ : GA.ObsLine pA.lab J ℤ) (ℓ' : GA.ObsLine pA.lab J' ℤ) (hℓ : HEq ℓ ℓ') :
    HEq (e J x y p v ℓ) (e J' x y' p' v ℓ') := by
  subst hJ
  obtain rfl : y = y' := Subtype.ext (eq_of_heq hy)
  obtain rfl := eq_of_heq hℓ
  rfl

theorem pointMap_E_heq {J J' : Finset κ} (hJ : J = J') {W : Type} [TopologicalSpace W] (w0 : W)
    (n : ℕ) (φ : C(W, GA.E pA.lab J)) (φ' : C(W, GA.E pA.lab J'))
    (h : ∀ w (b : κ) (hb : b ∈ J) (hb' : b ∈ J'), HEq (φ w ⟨b, hb⟩) (φ' w ⟨b, hb'⟩))
    (hm : Set.MapsTo φ {w0}ᶜ {0}ᶜ) (hm' : Set.MapsTo φ' {w0}ᶜ {0}ᶜ) (ℓ : HA.pointH ℤ w0 n) :
    HEq (HA.pointMap ℤ w0 (0 : GA.E pA.lab J) n φ hm ℓ)
      (HA.pointMap ℤ w0 (0 : GA.E pA.lab J') n φ' hm' ℓ) := by
  subst hJ
  have : φ = φ' := ContinuousMap.ext fun w => funext fun b => eq_of_heq (h w b.1 b.2 b.2)
  subst this
  rfl

theorem reg_heq {J J' : Finset κ} (hJ : J = J') {W : Type} [TopologicalSpace W]
    (χ : C(W, pA.Regular J)) (χ' : C(W, pA.Regular J'))
    (h : ∀ z, HEq (χ z).val (χ' z).val) (y : W) (y' : pA.Regular J) (y'' : pA.Regular J')
    (hy : HEq y'.val y''.val) (n : ℕ) (hm : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hm' : Set.MapsTo χ' {y}ᶜ {y''}ᶜ) (u : HA.pointH ℤ y n) :
    HEq (HA.pointMap ℤ y y' n χ hm u) (HA.pointMap ℤ y y'' n χ' hm' u) := by
  subst hJ
  have : χ = χ' := ContinuousMap.ext fun z => Subtype.ext (eq_of_heq (h z))
  subst this
  obtain rfl : y' = y'' := Subtype.ext (eq_of_heq hy)
  rfl

theorem bdr_heq {J J' : Finset κ} (hJ : J = J') {W : Type} [TopologicalSpace W]
    (χ : C(W, GA.BoundaryRegular pA J)) (χ' : C(W, GA.BoundaryRegular pA J'))
    (h : ∀ z, HEq (χ z).val.val (χ' z).val.val) (y : W) (y' : GA.BoundaryRegular pA J)
    (y'' : GA.BoundaryRegular pA J') (hy : HEq y'.val.val y''.val.val) (n : ℕ)
    (hm : Set.MapsTo χ {y}ᶜ {y'}ᶜ) (hm' : Set.MapsTo χ' {y}ᶜ {y''}ᶜ) (u : HA.pointH ℤ y n) :
    HEq (HA.pointMap ℤ y y' n χ hm u) (HA.pointMap ℤ y y'' n χ' hm' u) := by
  subst hJ
  have : χ = χ' :=
    ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (eq_of_heq (h z)))
  subst this
  obtain rfl : y' = y'' := Subtype.ext (Subtype.ext (eq_of_heq hy))
  rfl

end Cast

/-! ### The transport -/

section Transport

variable {Z S μ κ : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [PartialOrder S]
  [Fintype S] [DecidableEq μ] [Fintype μ] [DecidableEq κ] {d : ℤ}
  (SA : StratifiedAtlas Z S μ d) (hv : ClosedStratumValid SA) (s0 : S)
  (htop : ∀ t : S, t ≤ s0) (hbdry : SA.baseStrata.boundary = {t | t < s0})
  (hdim : SA.baseStrata.dim s0 = d) (pA : GA.Atlas Z κ d) (f : μ → κ)
  (hc : ∀ I : Finset μ, SA.atlas.charts.space I ≃ₜ pA.charts.space (I.image f))
  (hr : IsRestriction SA.atlas.toPre pA.toPre f (fun x y => x = y) hc)

local notation "cA" => closedAtlas SA hv s0

/-- The closed top stratum is the whole space. -/
def topBase : ↥(closedStratum SA.baseStrata s0) ≃ₜ Z where
  toFun x := x.val
  invFun x := ⟨x, htop _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

def topChart (I : Finset μ) : (closedAtlas SA hv s0).charts.space I ≃ₜ SA.atlas.charts.space I
    where
  toFun y := y.val
  invFun y := ⟨y, htop _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

include hr

def ridx : μ ≃ ↥(Set.range f) := Equiv.ofInjective f hr.1

theorem upS (I : Finset μ) : GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)) = I.image f := by
  ext b
  rw [GA.mem_upSet]
  constructor
  · rintro ⟨hb, h⟩
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h
    exact Finset.mem_image.2 ⟨a, ha, congrArg Subtype.val he⟩
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact ⟨⟨a, rfl⟩, Finset.mem_image.2 ⟨a, ha, rfl⟩⟩

theorem base_heq (x : Z) : HEq (hc ∅ (SA.atlas.base x)) (pA.base x) :=
  hr.2.2.2.2.2.2.2.2.2.2 x x rfl

theorem sub : GA.IsSubatlas pA (Set.range f) := by
  intro x
  obtain ⟨I, y, hy, hf⟩ := SA.atlas.cover x
  refine ⟨I.image f, ?_, hc I y, (hr.2.2.2.2.2.1 I y).1 hy, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_subset_range _ _
  · exact footEmpty pA (Finset.image_empty f) _ _ (base_heq SA pA f hc hr x) _
      ((hr.2.2.2.2.2.2.2.1 ∅ I y (SA.atlas.base x)).1 hf)

theorem hv' : GA.RestrictionValid pA (Set.range f) :=
  GA.restrictionValid_of_isSubatlas pA (sub SA pA f hc hr)

/-- The charts of the closed stratum atlas in the restriction of `pA`. -/
def hh (I : Finset μ) : (closedAtlas SA hv s0).charts.space I ≃ₜ
    (pA.restrict (Set.range f) (hv' SA pA f hc hr)).charts.space
      (I.image (ridx SA pA f hc hr)) :=
  (topChart SA hv s0 htop I).trans ((hc I).trans (castSp pA (upS SA pA f hc hr I).symm))

omit hr in
theorem mem_bd_iff' (hb : SA.baseStrata.boundary = {t | t < s0}) (I : Finset μ)
    (y : SA.atlas.charts.space I) :
    y ∈ SA.atlas.charts.bd I ↔ SA.chartLevel I y < s0 := by
  rw [← SA.chart_bd I, Set.mem_preimage, hb]
  rfl

include hbdry

theorem isR : IsRestriction (closedAtlas SA hv s0).toPre
    (pA.restrict (Set.range f) (hv' SA pA f hc hr)).toPre (ridx SA pA f hc hr)
    (fun x y => y = topBase SA s0 htop x) (hh SA hv s0 htop pA f hc hr) := by
  have hr' := hr
  obtain ⟨_, hlab, hact, hcoord, hfoot, hreg, hbd, hF, _, _, _⟩ := hr'
  refine ⟨(ridx SA pA f hc hr).injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact hlab a
  · intro I c c' hcc y
    have e := upS SA pA f hc hr I
    let c'' : GA.Gamma pA.lab (I.image f) :=
      fun b => GA.gammaUp c' ⟨b.1, e.symm ▸ b.2⟩
    have h'' : ∀ a : ↥I, HEq (c'' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (c a) :=
      fun a => hcc a
    have h1 := hact I c c'' h'' y.val
    change castSp pA e.symm (hc I (SA.atlas.charts.act I c y.val)) =
      pA.charts.act (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)))
        (GA.gammaUp c') (castSp pA e.symm (hc I y.val))
    refine (congrArg (castSp pA e.symm) h1).trans ?_
    exact castSp_act pA e.symm c'' (GA.gammaUp c') (fun _ _ _ => rfl) _
  · intro I a y
    have e := upS SA pA f hc hr I
    have hm : f a.1 ∈ I.image f := Finset.mem_image_of_mem f a.2
    exact (castSp_coord pA e.symm (f a.1) hm (e.symm ▸ hm) (hc I y.val)).trans
      (hcoord I a y.val)
  · intro I J hIJ y
    change y.val ∈ SA.atlas.charts.foot I J ↔
      castSp pA (upS SA pA f hc hr I).symm (hc I y.val) ∈ pA.charts.foot
        (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)))
        (GA.upSet (Set.range f) (J.image (ridx SA pA f hc hr)))
    rw [castSp_foot pA (upS SA pA f hc hr I).symm (upS SA pA f hc hr J).symm]
    exact hfoot I J hIJ y.val
  · intro I y
    change y.val ∈ SA.atlas.charts.reg I ↔
      castSp pA (upS SA pA f hc hr I).symm (hc I y.val) ∈
        pA.charts.reg (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)))
    rw [castSp_reg pA (upS SA pA f hc hr I).symm]
    exact hreg I y.val
  · intro I y
    change SA.chartLevel I y.val < s0 ↔
      castSp pA (upS SA pA f hc hr I).symm (hc I y.val) ∈
        pA.charts.bd (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)))
    rw [castSp_bd pA (upS SA pA f hc hr I).symm]
    exact (mem_bd_iff' SA s0 hbdry I y.val).symm.trans (hbd I y.val)
  · intro I J y x
    refine (foot_closed SA hv s0 I J y x).trans ?_
    refine (hF I J y.val x.val).trans ?_
    refine Iff.trans ?_ (GA.foot_restrict_iff pA.transitions _ _ _ _).symm
    exact (castSp_Foot pA (upS SA pA f hc hr I).symm (upS SA pA f hc hr J).symm
      (hc J y.val) (hc I x.val)).symm
  · exact fun x => ⟨topBase SA s0 htop x, rfl⟩
  · exact fun y => ⟨(topBase SA s0 htop).symm y, ((topBase SA s0 htop).apply_symm_apply y).symm⟩
  · intro x y hy
    subst hy
    change HEq (castSp pA (upS SA pA f hc hr ∅).symm (hc ∅ (SA.atlas.base x.val)))
      (pA.base x.val)
    exact (castSp_heq pA _ _).trans (base_heq SA pA f hc hr x.val)

include hdim

/-- The orientation system on the closed top stratum. -/
def Oc (O : GA.OrientationSystem Z ℤ) :
    GA.OrientationSystem ↥(closedStratum SA.baseStrata s0) ℤ :=
  pullbackOrientation (topBase SA s0 htop) O

/-- The identification of `pA` transported to the closed top stratum. -/
def ec (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) :
    GA.OrientationIdentification (closedAtlas SA hv s0) ℤ (Oc SA s0 htop O) :=
  pullbackIdentification (isR SA hv s0 htop hbdry pA f hc hr) hdim O
    (ImplicitAtlas.Full.VA.restrictFrames pA (Set.range f) (hv' SA pA f hc hr) ℤ O e)

theorem compatible_ec (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (he : GA.CompatibleIdentification pA ℤ O e) :
    GA.CompatibleIdentification (closedAtlas SA hv s0) ℤ (Oc SA s0 htop O)
      (ec SA hv s0 htop hbdry hdim pA f hc hr O e) :=
  compatible_pullback (isR SA hv s0 htop hbdry pA f hc hr) hdim O _
    (ImplicitAtlas.Full.GA.UniversalIdent.compatible_restrict (hv' SA pA f hc hr) O e he)

include htop in
theorem locallyOrientable_closed (hlo : GA.LocallyOrientable pA) :
    GA.LocallyOrientable (closedAtlas SA hv s0) :=
  (GA.locallyOrientableOver_int_iff _).1
    (locallyOrientable_pullback (isR SA hv s0 htop hbdry pA f hc hr) hdim
      ((GA.locallyOrientableOver_int_iff _).2
        (ImplicitAtlas.Full.GA.UniversalIdent.locallyOrientable_restrict
          (hv' SA pA f hc hr) hlo)))

omit hbdry hdim

/-! ### The comparison of values -/

/-- A regular point of the closed stratum atlas, read in `pA`. -/
def regT (I : Finset μ) (y : (closedAtlas SA hv s0).Regular I) : pA.Regular (I.image f) :=
  ⟨hc I y.val.val, (hr.2.2.2.2.2.1 I y.val.val).1 y.property⟩

def chiT (I : Finset μ) : C((closedAtlas SA hv s0).Regular I, pA.Regular (I.image f)) :=
  ⟨regT SA hv s0 pA f hc hr I,
    ((hc I).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

theorem chiT_injective (I : Finset μ) : Function.Injective (chiT SA hv s0 pA f hc hr I) := by
  intro a b h
  have h1 : hc I a.val.val = hc I b.val.val := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext ((hc I).injective h1))

theorem mapsTo_chiT (I : Finset μ) (y : (closedAtlas SA hv s0).Regular I) :
    Set.MapsTo (chiT SA hv s0 pA f hc hr I) {y}ᶜ {regT SA hv s0 pA f hc hr I y}ᶜ :=
  fun _ hz h => hz (chiT_injective SA hv s0 pA f hc hr I h)

theorem footT (I : Finset μ) (x : ↥(closedStratum SA.baseStrata s0))
    (y : (closedAtlas SA hv s0).Regular I)
    (hf : GA.Foot (closedAtlas SA hv s0).transitions ∅ I y.val ((closedAtlas SA hv s0).base x)) :
    GA.Foot pA.transitions ∅ (I.image f) (regT SA hv s0 pA f hc hr I y).val (pA.base x.val) := by
  rw [foot_closed] at hf
  exact footEmpty pA (Finset.image_empty f) _ _ (base_heq SA pA f hc hr x.val) _
    ((hr.2.2.2.2.2.2.2.1 ∅ I y.val.val (SA.atlas.base x.val)).1 hf)

include hbdry

theorem bdT (I : Finset μ) (y : (closedAtlas SA hv s0).Regular I) :
    y.val ∈ (closedAtlas SA hv s0).charts.bd I ↔
      (regT SA hv s0 pA f hc hr I y).val ∈ pA.charts.bd (I.image f) := by
  change SA.chartLevel I y.val.val < s0 ↔ hc I y.val.val ∈ pA.charts.bd (I.image f)
  exact (mem_bd_iff' SA s0 hbdry I y.val.val).symm.trans (hr.2.2.2.2.2.2.1 I y.val.val)

def chiB (I : Finset μ) :
    C(GA.BoundaryRegular (closedAtlas SA hv s0) I, GA.BoundaryRegular pA (I.image f)) :=
  ⟨fun z => ⟨regT SA hv s0 pA f hc hr I z.val, (bdT SA hv s0 hbdry pA f hc hr I z.val).1 z.property⟩,
    ((chiT SA hv s0 pA f hc hr I).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem mapsTo_chiB (I : Finset μ) (y : (closedAtlas SA hv s0).Regular I)
    (hb : y.val ∈ (closedAtlas SA hv s0).charts.bd I)
    (hb' : (regT SA hv s0 pA f hc hr I y).val ∈ pA.charts.bd (I.image f)) :
    Set.MapsTo (chiB SA hv s0 hbdry pA f hc hr I)
      {(⟨y, hb⟩ : GA.BoundaryRegular (closedAtlas SA hv s0) I)}ᶜ
      {(⟨regT SA hv s0 pA f hc hr I y, hb'⟩ : GA.BoundaryRegular pA (I.image f))}ᶜ := by
  intro z hz h
  apply hz
  have h1 : chiT SA hv s0 pA f hc hr I z.val = chiT SA hv s0 pA f hc hr I y :=
    congrArg Subtype.val (Set.mem_singleton_iff.mp h)
  exact Set.mem_singleton_iff.mpr (Subtype.ext (chiT_injective SA hv s0 pA f hc hr I h1))

include hdim

include htop in
theorem regDimT (I : Finset μ) :
    GA.regDim (closedAtlas SA hv s0) I = GA.regDim pA (I.image f) := by
  rw [regDim_img (isR SA hv s0 htop hbdry pA f hc hr) hdim I,
    ImplicitAtlas.Full.VA.regDim_restrict pA (Set.range f) (hv' SA pA f hc hr),
    upS SA pA f hc hr I]

/-- The reindexing map composed with the transport map of obstruction spaces. -/
def psiE (I : Finset μ) : C(GA.E (closedAtlas SA hv s0).lab I,
    GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)))) :=
  (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx SA pA f hc hr))).comp
    ⟨phi (isR SA hv s0 htop hbdry pA f hc hr) (memI I),
      (phi (isR SA hv s0 htop hbdry pA f hc hr) (memI I)).continuous⟩

theorem psiE_coord (I : Finset μ) (w : GA.E (closedAtlas SA hv s0).lab I) (a : ↥I)
    (hm : f a.1 ∈ GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr))) :
    HEq (psiE SA hv s0 htop hbdry pA f hc hr I w ⟨f a.1, hm⟩) (w a) :=
  phi_heq (isR SA hv s0 htop hbdry pA f hc hr) (memI I) w a

theorem psiE_mapsTo (I : Finset μ) :
    Set.MapsTo (psiE SA hv s0 htop hbdry pA f hc hr I) {0}ᶜ {0}ᶜ := by
  intro w hw
  refine ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _ ?_
  intro h
  apply hw
  have h0 := Set.mem_singleton_iff.mp h
  rw [← phi_zero (isR SA hv s0 htop hbdry pA f hc hr) (memI I)] at h0
  exact Set.mem_singleton_iff.mpr
    ((phi (isR SA hv s0 htop hbdry pA f hc hr) (memI I)).injective h0)

include htop in
theorem exists_phi (I : Finset μ) :
    ∃ φ : C(GA.E (closedAtlas SA hv s0).lab I, GA.E pA.lab (I.image f)),
      (∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a)) ∧
      Set.MapsTo φ {0}ᶜ {0}ᶜ ∧
      GA.dimE (closedAtlas SA hv s0).lab I = GA.dimE pA.lab (I.image f) := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_phi_aux pA (closedAtlas SA hv s0).lab I f
    (upS SA pA f hc hr I)
    ⟨psiE SA hv s0 htop hbdry pA f hc hr I,
      fun w a hm => psiE_coord SA hv s0 htop hbdry hdim pA f hc hr I w a hm,
      psiE_mapsTo SA hv s0 htop hbdry hdim pA f hc hr I,
      (dim_eq (isR SA hv s0 htop hbdry pA f hc hr) (memI I)).trans
        (ImplicitAtlas.Full.VA.dimE_restrict pA.lab (Set.range f) _)⟩
  exact ⟨φ, fun w a => h1 w a _, h2, h3⟩

theorem obs_heq (I : Finset μ)
    (φ : C(GA.E (closedAtlas SA hv s0).lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hE : GA.dimE (closedAtlas SA hv s0).lab I = GA.dimE pA.lab (I.image f))
    (ℓ : GA.ObsLine (closedAtlas SA hv s0).lab I ℤ) :
    HEq (ImplicitAtlas.Full.VA.obsReindex pA.lab (Set.range f) (I.image (ridx SA pA f hc hr)) ℤ
        (obsEq (R := ℤ) (isR SA hv s0 htop hbdry pA f hc hr) (memI I) ℓ))
      ((obsLineMap φ hφ hE).hom ℓ) := by
  set hr1 := isR SA hv s0 htop hbdry pA f hc hr with hhr1
  have h2 : HEq ((obsLineMap φ hφ hE).hom ℓ)
      (HA.pointMap ℤ (0 : GA.E (closedAtlas SA hv s0).lab I) (0 : GA.E pA.lab (I.image f))
        (GA.dimE (closedAtlas SA hv s0).lab I) φ hφ ℓ) :=
    heq_eqToHom _ _
  have hmphi : Set.MapsTo (⟨phi hr1 (memI I), (phi hr1 (memI I)).continuous⟩ :
      C(GA.E (closedAtlas SA hv s0).lab I,
        GA.E (pA.restrict (Set.range f) (hv' SA pA f hc hr)).lab
          (I.image (ridx SA pA f hc hr)))) {0}ᶜ {0}ᶜ :=
    mapsTo_homeo _ _ _ (phi_zero hr1 (memI I))
  have h3 := ImplicitAtlas.Full.GA.UniversalIdent.rho_heq (A := pA)
    (S := Set.range f) (R := ℤ) (I.image (ridx SA pA f hc hr)) (obsEq (R := ℤ) hr1 (memI I) ℓ)
  have h4 : HEq (HA.pointMap ℤ
        (0 : GA.E (pA.lab.restrict (Set.range f)) (I.image (ridx SA pA f hc hr)))
        (0 : GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr))))
        (GA.dimE (pA.lab.restrict (Set.range f)) (I.image (ridx SA pA f hc hr)))
        (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx SA pA f hc hr)))
        (ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _)
        (obsEq (R := ℤ) hr1 (memI I) ℓ))
      (HA.pointMap ℤ
        (0 : GA.E (pA.lab.restrict (Set.range f)) (I.image (ridx SA pA f hc hr)))
        (0 : GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr))))
        (GA.dimE (closedAtlas SA hv s0).lab I)
        (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx SA pA f hc hr)))
        (ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _)
        (HA.pointMap ℤ (0 : GA.E (closedAtlas SA hv s0).lab I)
          (0 : GA.E (pA.restrict (Set.range f) (hv' SA pA f hc hr)).lab
            (I.image (ridx SA pA f hc hr)))
          (GA.dimE (closedAtlas SA hv s0).lab I)
          ⟨phi hr1 (memI I), (phi hr1 (memI I)).continuous⟩ hmphi ℓ)) :=
    heq_pointMap rfl rfl _ _ _ (dim_eq hr1 (memI I)).symm (obsEq_heq hr1 (memI I) ℓ)
  have h5 := (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp (R := ℤ)
    (0 : GA.E (closedAtlas SA hv s0).lab I)
    (0 : GA.E (pA.lab.restrict (Set.range f)) (I.image (ridx SA pA f hc hr)))
    (0 : GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr))))
    (GA.dimE (closedAtlas SA hv s0).lab I)
    ⟨phi hr1 (memI I), (phi hr1 (memI I)).continuous⟩
    (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx SA pA f hc hr)))
    hmphi (ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _) ℓ).symm
  have h6 := pointMap_E_heq pA (upS SA pA f hc hr I) (0 : GA.E (closedAtlas SA hv s0).lab I)
    (GA.dimE (closedAtlas SA hv s0).lab I)
    (psiE SA hv s0 htop hbdry pA f hc hr I) φ
    (fun w b hb hb' => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb'
      exact (psiE_coord SA hv s0 htop hbdry hdim pA f hc hr I w ⟨a, ha⟩ hb).trans
        (hφ0 w ⟨a, ha⟩).symm)
    (psiE_mapsTo SA hv s0 htop hbdry hdim pA f hc hr I) hφ ℓ
  exact h3.trans (h4.trans ((heq_of_eq h5).trans (h6.trans h2.symm)))

/-- The value of `e` at the transported point, along `φ`. -/
theorem lhs_heq (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (I : Finset μ) (x : ↥(closedStratum SA.baseStrata s0))
    (y : (closedAtlas SA hv s0).Regular I)
    (hf : GA.Foot (closedAtlas SA hv s0).transitions ∅ I y.val ((closedAtlas SA hv s0).base x))
    (y' : pA.Regular (I.image f)) (hy' : y'.val = hc I y.val.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base x.val))
    (φ : C(GA.E (closedAtlas SA hv s0).lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hE : GA.dimE (closedAtlas SA hv s0).lab I = GA.dimE pA.lab (I.image f))
    (v : (Oc SA s0 htop O).fiber x) (ℓ : GA.ObsLine (closedAtlas SA hv s0).lab I ℤ) :
    HEq (e (I.image f) x.val y' hf' (pullbackFiber (topBase SA s0 htop) O x v)
        ((obsLineMap φ hφ hE).hom ℓ))
      (chartEq (R := ℤ) (isR SA hv s0 htop hbdry pA f hc hr) hdim I y
        (ec SA hv s0 htop hbdry hdim pA f hc hr O e I x y hf v ℓ)) := by
  set hr1 := isR SA hv s0 htop hbdry pA f hc hr with hhr1
  have h1 := chartEq_pullbackIdentification hr1 hdim O
    (ImplicitAtlas.Full.VA.restrictFrames pA (Set.range f) (hv' SA pA f hc hr) ℤ O e)
    I x y hf v ℓ
  unfold ec
  rw [ImplicitAtlas.Full.GA.UniversalIdent.frames_apply] at h1
  refine HEq.trans ?_ (heq_of_eq h1).symm
  refine HEq.symm (HEq.trans (ImplicitAtlas.Full.GA.UniversalIdent.kap_symm_heq
    (hv' SA pA f hc hr) _ _ _) ?_)
  refine ident_heq pA O e x.val _ (upS SA pA f hc hr I)
    _ y' ?_ _ hf' _ _ (obs_heq SA hv s0 htop hbdry hdim pA f hc hr I φ hφ0 hφ hE ℓ)
  rw [hy']
  exact castSp_heq pA _ _

theorem interior_value (O : GA.OrientationSystem Z ℤ)
    (e : GA.OrientationIdentification pA ℤ O)
    (I : Finset μ) (x : ↥(closedStratum SA.baseStrata s0))
    (y : (closedAtlas SA hv s0).Regular I)
    (hf : GA.Foot (closedAtlas SA hv s0).transitions ∅ I y.val ((closedAtlas SA hv s0).base x))
    (y' : pA.Regular (I.image f)) (hy' : y'.val = hc I y.val.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base x.val))
    (hb : y.val ∉ (closedAtlas SA hv s0).charts.bd I) (hb' : y'.val ∉ pA.charts.bd (I.image f))
    (φ : C(GA.E (closedAtlas SA hv s0).lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hE : GA.dimE (closedAtlas SA hv s0).lab I = GA.dimE pA.lab (I.image f))
    (χ : C((closedAtlas SA hv s0).Regular I, pA.Regular (I.image f)))
    (hχ0 : ∀ z, (χ z).val = hc I z.val.val) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hn : GA.regDim (closedAtlas SA hv s0) I = GA.regDim pA (I.image f))
    (v : (Oc SA s0 htop O).fiber x) (ℓ : GA.ObsLine (closedAtlas SA hv s0).lab I ℤ) :
    e (I.image f) x.val y' hf' (pullbackFiber (topBase SA s0 htop) O x v)
        ((obsLineMap φ hφ hE).hom ℓ) =
      (interiorLineMap _ _ χ hχ hb hb' hn).hom
        (ec SA hv s0 htop hbdry hdim pA f hc hr O e I x y hf v ℓ) := by
  apply eq_of_heq
  refine (lhs_heq SA hv s0 htop hbdry hdim pA f hc hr O e I x y hf y' hy' hf' φ hφ0 hφ hE v ℓ).trans
    ?_
  set u := ec SA hv s0 htop hbdry hdim pA f hc hr O e I x y hf v ℓ with hu
  set hr1 := isR SA hv s0 htop hbdry pA f hc hr with hhr1
  have hR : HEq ((interiorLineMap _ _ χ hχ hb hb' hn).hom u)
      (HA.pointMap ℤ y y' (GA.regDim (closedAtlas SA hv s0) I) χ hχ
        ((eqToHom (GA.chartLine_of_not_bd (closedAtlas SA hv s0) I y hb ℤ)).hom u)) :=
    (heq_eqToHom _ _).trans (heq_eqToHom _ _)
  refine (chartEq_heq_int hr1 hdim I y hb u).trans (HEq.trans ?_ hR.symm)
  exact reg_heq pA (upS SA pA f hc hr I)
    ⟨chi hr1 I, (chi hr1 I).continuous⟩ χ
    (fun z => by
      rw [hχ0 z]
      exact castSp_heq pA _ _)
    y (chi hr1 I y) y' (by
      rw [hy']
      exact castSp_heq pA _ _) _ (mapsTo_homeo _ _ _ rfl) hχ _

theorem boundary_value (O : GA.OrientationSystem Z ℤ)
    (e : GA.OrientationIdentification pA ℤ O)
    (I : Finset μ) (x : ↥(closedStratum SA.baseStrata s0))
    (y : (closedAtlas SA hv s0).Regular I)
    (hf : GA.Foot (closedAtlas SA hv s0).transitions ∅ I y.val ((closedAtlas SA hv s0).base x))
    (y' : pA.Regular (I.image f)) (hy' : y'.val = hc I y.val.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base x.val))
    (hb : y.val ∈ (closedAtlas SA hv s0).charts.bd I) (hb' : y'.val ∈ pA.charts.bd (I.image f))
    (φ : C(GA.E (closedAtlas SA hv s0).lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hE : GA.dimE (closedAtlas SA hv s0).lab I = GA.dimE pA.lab (I.image f))
    (χ : C(GA.BoundaryRegular (closedAtlas SA hv s0) I, GA.BoundaryRegular pA (I.image f)))
    (hχ0 : ∀ z, (χ z).val.val = hc I z.val.val.val)
    (hχ : Set.MapsTo χ {(⟨y, hb⟩ : GA.BoundaryRegular (closedAtlas SA hv s0) I)}ᶜ
      {(⟨y', hb'⟩ : GA.BoundaryRegular pA (I.image f))}ᶜ)
    (hn : GA.regDim (closedAtlas SA hv s0) I = GA.regDim pA (I.image f))
    (v : (Oc SA s0 htop O).fiber x) (ℓ : GA.ObsLine (closedAtlas SA hv s0).lab I ℤ) :
    e (I.image f) x.val y' hf' (pullbackFiber (topBase SA s0 htop) O x v)
        ((obsLineMap φ hφ hE).hom ℓ) =
      (boundaryLineMap _ _ χ hb hb' hχ hn).hom
        (ec SA hv s0 htop hbdry hdim pA f hc hr O e I x y hf v ℓ) := by
  apply eq_of_heq
  refine (lhs_heq SA hv s0 htop hbdry hdim pA f hc hr O e I x y hf y' hy' hf' φ hφ0 hφ hE v ℓ).trans
    ?_
  set u := ec SA hv s0 htop hbdry hdim pA f hc hr O e I x y hf v ℓ with hu
  set hr1 := isR SA hv s0 htop hbdry pA f hc hr with hhr1
  have hR : HEq ((boundaryLineMap _ _ χ hb hb' hχ hn).hom u)
      (HA.pointMap ℤ (⟨y, hb⟩ : GA.BoundaryRegular (closedAtlas SA hv s0) I)
        (⟨y', hb'⟩ : GA.BoundaryRegular pA (I.image f))
        (GA.regDim (closedAtlas SA hv s0) I - 1) χ hχ
        ((eqToHom (GA.chartLine_of_bd (closedAtlas SA hv s0) I y hb ℤ)).hom u)) :=
    (heq_eqToHom _ _).trans (heq_eqToHom _ _)
  refine (chartEq_heq_bd hr1 hdim I y hb u).trans (HEq.trans ?_ hR.symm)
  have hb1 : (chi hr1 I y).val ∈ pA.charts.bd
      (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr))) :=
    (R_bd hr1 I y.val).1 hb
  exact bdr_heq pA (upS SA pA f hc hr I)
    ⟨beta hr1 I, (beta hr1 I).continuous⟩ χ
    (fun z => by
      rw [hχ0 z]
      exact castSp_heq pA _ _)
    ⟨y, hb⟩ ⟨chi hr1 I y, hb1⟩ ⟨y', hb'⟩ (by
      change HEq (chi hr1 I y).val y'.val
      rw [hy']
      exact castSp_heq pA _ _) _ (mapsTo_homeo _ _ _ rfl) hχ _

end Transport

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar

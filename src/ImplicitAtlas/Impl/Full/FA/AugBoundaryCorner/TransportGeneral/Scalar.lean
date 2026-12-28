import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Main
import ImplicitAtlas.Specs.Full.FA.AugCornerTransport

/-!
Values of the global change of coefficients on an atlas identified with a subatlas of a reference
atlas (Pardon (4.3.1) and Definition 7.5.3 (iv)): the integral identification of the reference is
transported to the atlas, and its extension of scalars reads the reference values.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom heq_pointMap)
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_unique)
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar (castSp castSp_heq castSp_act
  castSp_coord castSp_foot castSp_reg castSp_bd castSp_Foot footEmpty exists_phi_aux ident_heq
  pointMap_E_heq reg_heq interiorLineMap_injective phi thetaO thetaO_tcongr thetaX e_thetaX eAdd
  bc bc_spec bcLin_tmul obs_gen exists_tensor_gen psi tcongr)
open scoped TensorProduct Classical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

section Transport

variable {X Z ι μ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [DecidableEq ι] [Fintype ι] [DecidableEq μ]
  {d : ℤ} (A : GA.Atlas X ι d) (pA : GA.Atlas Z μ d) (f : ι → μ) (tb : X ≃ₜ Z)
  (h : ∀ I : Finset ι, A.charts.space I ≃ₜ pA.charts.space (I.image f))
  (hr : IsRestriction A.toPre pA.toPre f (fun x z => z = tb x) h)

include hr

def ridx : ι ≃ ↥(Set.range f) := Equiv.ofInjective f hr.1

theorem upS (I : Finset ι) : GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr)) = I.image f := by
  ext b
  rw [GA.mem_upSet]
  constructor
  · rintro ⟨hb, hh⟩
    obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hh
    exact Finset.mem_image.2 ⟨a, ha, congrArg Subtype.val he⟩
  · intro hh
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hh
    exact ⟨⟨a, rfl⟩, Finset.mem_image.2 ⟨a, ha, rfl⟩⟩

theorem base_heq (x : X) : HEq (h ∅ (A.base x)) (pA.base (tb x)) :=
  hr.2.2.2.2.2.2.2.2.2.2 x (tb x) rfl

theorem sub : GA.IsSubatlas pA (Set.range f) := by
  intro z
  obtain ⟨x, rfl⟩ := tb.surjective z
  obtain ⟨I, y, hy, hf⟩ := A.covering x
  refine ⟨I.image f, ?_, h I y, (hr.2.2.2.2.2.1 I y).1 hy, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_subset_range _ _
  · exact footEmpty pA (Finset.image_empty f) _ _ (base_heq A pA f tb h hr x) _
      ((hr.2.2.2.2.2.2.2.1 ∅ I y (A.base x)).1 hf)

theorem hv' : GA.RestrictionValid pA (Set.range f) :=
  GA.restrictionValid_of_isSubatlas pA (sub A pA f tb h hr)

/-- The charts of the atlas in the restriction of the reference. -/
def hh (I : Finset ι) : A.charts.space I ≃ₜ
    (pA.restrict (Set.range f) (hv' A pA f tb h hr)).charts.space
      (I.image (ridx A pA f tb h hr)) :=
  (h I).trans (castSp pA (upS A pA f tb h hr I).symm)

theorem isR : IsRestriction A.toPre
    (pA.restrict (Set.range f) (hv' A pA f tb h hr)).toPre (ridx A pA f tb h hr)
    (fun x y => y = tb x) (hh A pA f tb h hr) := by
  have hr' := hr
  obtain ⟨_, hlab, hact, hcoord, hfoot, hreg, hbd, hF, _, _, _⟩ := hr'
  refine ⟨(ridx A pA f tb h hr).injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact hlab a
  · intro I c c' hcc y
    have e := upS A pA f tb h hr I
    let c'' : GA.Gamma pA.lab (I.image f) :=
      fun b => GA.gammaUp c' ⟨b.1, e.symm ▸ b.2⟩
    have h'' : ∀ a : ↥I, HEq (c'' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (c a) :=
      fun a => hcc a
    have h1 := hact I c c'' h'' y
    change castSp pA e.symm (h I (A.charts.act I c y)) =
      pA.charts.act (GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr)))
        (GA.gammaUp c') (castSp pA e.symm (h I y))
    refine (congrArg (castSp pA e.symm) h1).trans ?_
    exact castSp_act pA e.symm c'' (GA.gammaUp c') (fun _ _ _ => rfl) _
  · intro I a y
    have e := upS A pA f tb h hr I
    have hm : f a.1 ∈ I.image f := Finset.mem_image_of_mem f a.2
    exact (castSp_coord pA e.symm (f a.1) hm (e.symm ▸ hm) (h I y)).trans
      (hcoord I a y)
  · intro I J hIJ y
    change y ∈ A.charts.foot I J ↔
      castSp pA (upS A pA f tb h hr I).symm (h I y) ∈ pA.charts.foot
        (GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr)))
        (GA.upSet (Set.range f) (J.image (ridx A pA f tb h hr)))
    rw [castSp_foot pA (upS A pA f tb h hr I).symm (upS A pA f tb h hr J).symm]
    exact hfoot I J hIJ y
  · intro I y
    change y ∈ A.charts.reg I ↔
      castSp pA (upS A pA f tb h hr I).symm (h I y) ∈
        pA.charts.reg (GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr)))
    rw [castSp_reg pA (upS A pA f tb h hr I).symm]
    exact hreg I y
  · intro I y
    change y ∈ A.charts.bd I ↔
      castSp pA (upS A pA f tb h hr I).symm (h I y) ∈
        pA.charts.bd (GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr)))
    rw [castSp_bd pA (upS A pA f tb h hr I).symm]
    exact hbd I y
  · intro I J y x
    refine (hF I J y x).trans ?_
    refine Iff.trans ?_ (GA.foot_restrict_iff pA.transitions _ _ _ _).symm
    exact (castSp_Foot pA (upS A pA f tb h hr I).symm (upS A pA f tb h hr J).symm
      (h J y) (h I x)).symm
  · exact fun x => ⟨tb x, rfl⟩
  · exact fun y => ⟨tb.symm y, (tb.apply_symm_apply y).symm⟩
  · intro x y hy
    subst hy
    change HEq (castSp pA (upS A pA f tb h hr ∅).symm (h ∅ (A.base x))) (pA.base (tb x))
    exact (castSp_heq pA _ _).trans (base_heq A pA f tb h hr x)

/-- The identification of the reference transported to the atlas. -/
def ec (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) :
    GA.OrientationIdentification A ℤ (pullbackOrientation tb O) :=
  pullbackIdentification (isR A pA f tb h hr) rfl O
    (ImplicitAtlas.Full.VA.restrictFrames pA (Set.range f) (hv' A pA f tb h hr) ℤ O e)

theorem compatible_ec (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (he : GA.CompatibleIdentification pA ℤ O e) :
    GA.CompatibleIdentification A ℤ (pullbackOrientation tb O) (ec A pA f tb h hr O e) :=
  compatible_pullback (isR A pA f tb h hr) rfl O _
    (ImplicitAtlas.Full.GA.UniversalIdent.compatible_restrict (hv' A pA f tb h hr) O e he)

theorem locallyOrientable_ref (hlo : GA.LocallyOrientable pA) : GA.LocallyOrientable A :=
  (GA.locallyOrientableOver_int_iff _).1
    (locallyOrientable_pullback (isR A pA f tb h hr) rfl
      ((GA.locallyOrientableOver_int_iff _).2
        (ImplicitAtlas.Full.GA.UniversalIdent.locallyOrientable_restrict
          (hv' A pA f tb h hr) hlo)))

/-! ### The comparison of values -/

/-- A regular point of the atlas, read in the reference. -/
def regT (I : Finset ι) (y : A.Regular I) : pA.Regular (I.image f) :=
  ⟨h I y.val, (hr.2.2.2.2.2.1 I y.val).1 y.property⟩

/-- The regular loci correspond. -/
def chiH (I : Finset ι) : A.Regular I ≃ₜ pA.Regular (I.image f) :=
  Homeomorph.subtype (h I) (fun y => hr.2.2.2.2.2.1 I y)

def chiT (I : Finset ι) : C(A.Regular I, pA.Regular (I.image f)) :=
  ⟨chiH A pA f tb h hr I, (chiH A pA f tb h hr I).continuous⟩

theorem chiT_injective (I : Finset ι) : Function.Injective (chiT A pA f tb h hr I) :=
  (chiH A pA f tb h hr I).injective

theorem chiT_isOpenEmbedding' (I : Finset ι) :
    Topology.IsOpenEmbedding (chiT A pA f tb h hr I) :=
  (chiH A pA f tb h hr I).isOpenEmbedding

theorem mapsTo_chiT (I : Finset ι) (y : A.Regular I) :
    Set.MapsTo (chiT A pA f tb h hr I) {y}ᶜ {regT A pA f tb h hr I y}ᶜ :=
  fun _ hz hh => hz (chiT_injective A pA f tb h hr I hh)

theorem footT (I : Finset ι) (x : X) (y : A.Regular I)
    (hf : GA.Foot A.transitions ∅ I y.val (A.base x)) :
    GA.Foot pA.transitions ∅ (I.image f) (regT A pA f tb h hr I y).val (pA.base (tb x)) :=
  footEmpty pA (Finset.image_empty f) _ _ (base_heq A pA f tb h hr x) _
    ((hr.2.2.2.2.2.2.2.1 ∅ I y.val (A.base x)).1 hf)

theorem bdT (I : Finset ι) (y : A.Regular I) :
    y.val ∈ A.charts.bd I ↔ (regT A pA f tb h hr I y).val ∈ pA.charts.bd (I.image f) :=
  hr.2.2.2.2.2.2.1 I y.val

theorem regDimT (I : Finset ι) : GA.regDim A I = GA.regDim pA (I.image f) := by
  rw [regDim_img (isR A pA f tb h hr) rfl I,
    ImplicitAtlas.Full.VA.regDim_restrict pA (Set.range f) (hv' A pA f tb h hr),
    upS A pA f tb h hr I]

/-- The reindexing map composed with the transport map of obstruction spaces. -/
def psiE (I : Finset ι) : C(GA.E A.lab I,
    GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr)))) :=
  (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx A pA f tb h hr))).comp
    ⟨phi (isR A pA f tb h hr) (memI I), (phi (isR A pA f tb h hr) (memI I)).continuous⟩

theorem psiE_coord (I : Finset ι) (w : GA.E A.lab I) (a : ↥I)
    (hm : f a.1 ∈ GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr))) :
    HEq (psiE A pA f tb h hr I w ⟨f a.1, hm⟩) (w a) :=
  phi_heq (isR A pA f tb h hr) (memI I) w a

theorem psiE_mapsTo (I : Finset ι) : Set.MapsTo (psiE A pA f tb h hr I) {0}ᶜ {0}ᶜ := by
  intro w hw
  refine ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _ ?_
  intro hh
  apply hw
  have h0 := Set.mem_singleton_iff.mp hh
  rw [← phi_zero (isR A pA f tb h hr) (memI I)] at h0
  exact Set.mem_singleton_iff.mpr ((phi (isR A pA f tb h hr) (memI I)).injective h0)

theorem exists_phiT (I : Finset ι) :
    ∃ φ : C(GA.E A.lab I, GA.E pA.lab (I.image f)),
      (∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a)) ∧
      Set.MapsTo φ {0}ᶜ {0}ᶜ ∧ GA.dimE A.lab I = GA.dimE pA.lab (I.image f) := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_phi_aux pA A.lab I f (upS A pA f tb h hr I)
    ⟨psiE A pA f tb h hr I,
      fun w a hm => psiE_coord A pA f tb h hr I w a hm,
      psiE_mapsTo A pA f tb h hr I,
      (dim_eq (isR A pA f tb h hr) (memI I)).trans
        (ImplicitAtlas.Full.VA.dimE_restrict pA.lab (Set.range f) _)⟩
  exact ⟨φ, fun w a => h1 w a _, h2, h3⟩

theorem obs_heq (I : Finset ι) (φ : C(GA.E A.lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ) (hE : GA.dimE A.lab I = GA.dimE pA.lab (I.image f))
    (ℓ : GA.ObsLine A.lab I ℤ) :
    HEq (ImplicitAtlas.Full.VA.obsReindex pA.lab (Set.range f) (I.image (ridx A pA f tb h hr)) ℤ
        (obsEq (R := ℤ) (isR A pA f tb h hr) (memI I) ℓ))
      ((obsLineMap φ hφ hE).hom ℓ) := by
  set hr1 := isR A pA f tb h hr with hhr1
  have h2 : HEq ((obsLineMap φ hφ hE).hom ℓ)
      (HA.pointMap ℤ (0 : GA.E A.lab I) (0 : GA.E pA.lab (I.image f))
        (GA.dimE A.lab I) φ hφ ℓ) :=
    heq_eqToHom _ _
  have hmphi : Set.MapsTo (⟨phi hr1 (memI I), (phi hr1 (memI I)).continuous⟩ :
      C(GA.E A.lab I,
        GA.E (pA.restrict (Set.range f) (hv' A pA f tb h hr)).lab
          (I.image (ridx A pA f tb h hr)))) {0}ᶜ {0}ᶜ :=
    mapsTo_homeo _ _ _ (phi_zero hr1 (memI I))
  have h3 := ImplicitAtlas.Full.GA.UniversalIdent.rho_heq (A := pA)
    (S := Set.range f) (R := ℤ) (I.image (ridx A pA f tb h hr)) (obsEq (R := ℤ) hr1 (memI I) ℓ)
  have h4 : HEq (HA.pointMap ℤ
        (0 : GA.E (pA.lab.restrict (Set.range f)) (I.image (ridx A pA f tb h hr)))
        (0 : GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr))))
        (GA.dimE (pA.lab.restrict (Set.range f)) (I.image (ridx A pA f tb h hr)))
        (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx A pA f tb h hr)))
        (ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _)
        (obsEq (R := ℤ) hr1 (memI I) ℓ))
      (HA.pointMap ℤ
        (0 : GA.E (pA.lab.restrict (Set.range f)) (I.image (ridx A pA f tb h hr)))
        (0 : GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr))))
        (GA.dimE A.lab I)
        (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx A pA f tb h hr)))
        (ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _)
        (HA.pointMap ℤ (0 : GA.E A.lab I)
          (0 : GA.E (pA.restrict (Set.range f) (hv' A pA f tb h hr)).lab
            (I.image (ridx A pA f tb h hr)))
          (GA.dimE A.lab I)
          ⟨phi hr1 (memI I), (phi hr1 (memI I)).continuous⟩ hmphi ℓ)) :=
    heq_pointMap rfl rfl _ _ _ (dim_eq hr1 (memI I)).symm (obsEq_heq hr1 (memI I) ℓ)
  have h5 := (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp (R := ℤ)
    (0 : GA.E A.lab I)
    (0 : GA.E (pA.lab.restrict (Set.range f)) (I.image (ridx A pA f tb h hr)))
    (0 : GA.E pA.lab (GA.upSet (Set.range f) (I.image (ridx A pA f tb h hr))))
    (GA.dimE A.lab I)
    ⟨phi hr1 (memI I), (phi hr1 (memI I)).continuous⟩
    (ImplicitAtlas.Full.VA.reindexMap pA.lab (Set.range f) (I.image (ridx A pA f tb h hr)))
    hmphi (ImplicitAtlas.Full.VA.reindexMap_mapsTo pA.lab (Set.range f) _) ℓ).symm
  have h6 := pointMap_E_heq pA (upS A pA f tb h hr I) (0 : GA.E A.lab I)
    (GA.dimE A.lab I)
    (psiE A pA f tb h hr I) φ
    (fun w b hb hb' => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb'
      exact (psiE_coord A pA f tb h hr I w ⟨a, ha⟩ hb).trans
        (hφ0 w ⟨a, ha⟩).symm)
    (psiE_mapsTo A pA f tb h hr I) hφ ℓ
  exact h3.trans (h4.trans ((heq_of_eq h5).trans (h6.trans h2.symm)))

/-- The value of `e` at the transported point, along `φ`. -/
theorem lhs_heq (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (I : Finset ι) (x : X) (y : A.Regular I)
    (hf : GA.Foot A.transitions ∅ I y.val (A.base x))
    (y' : pA.Regular (I.image f)) (hy' : y'.val = h I y.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base (tb x)))
    (φ : C(GA.E A.lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ) (hE : GA.dimE A.lab I = GA.dimE pA.lab (I.image f))
    (v : (pullbackOrientation tb O).fiber x) (ℓ : GA.ObsLine A.lab I ℤ) :
    HEq (e (I.image f) (tb x) y' hf' (pullbackFiber tb O x v) ((obsLineMap φ hφ hE).hom ℓ))
      (chartEq (R := ℤ) (isR A pA f tb h hr) rfl I y
        (ec A pA f tb h hr O e I x y hf v ℓ)) := by
  set hr1 := isR A pA f tb h hr with hhr1
  have h1 := chartEq_pullbackIdentification hr1 rfl O
    (ImplicitAtlas.Full.VA.restrictFrames pA (Set.range f) (hv' A pA f tb h hr) ℤ O e)
    I x y hf v ℓ
  unfold ec
  rw [ImplicitAtlas.Full.GA.UniversalIdent.frames_apply] at h1
  refine HEq.trans ?_ (heq_of_eq h1).symm
  refine HEq.symm (HEq.trans (ImplicitAtlas.Full.GA.UniversalIdent.kap_symm_heq
    (hv' A pA f tb h hr) _ _ _) ?_)
  refine ident_heq pA O e (tb x) _ (upS A pA f tb h hr I)
    _ y' ?_ _ hf' _ _ (obs_heq A pA f tb h hr I φ hφ0 hφ hE ℓ)
  rw [hy']
  exact castSp_heq pA _ _

theorem interior_value (O : GA.OrientationSystem Z ℤ)
    (e : GA.OrientationIdentification pA ℤ O)
    (I : Finset ι) (x : X) (y : A.Regular I)
    (hf : GA.Foot A.transitions ∅ I y.val (A.base x))
    (y' : pA.Regular (I.image f)) (hy' : y'.val = h I y.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base (tb x)))
    (hb : y.val ∉ A.charts.bd I) (hb' : y'.val ∉ pA.charts.bd (I.image f))
    (φ : C(GA.E A.lab I, GA.E pA.lab (I.image f)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ) (hE : GA.dimE A.lab I = GA.dimE pA.lab (I.image f))
    (χ : C(A.Regular I, pA.Regular (I.image f)))
    (hχ0 : ∀ z, (χ z).val = h I z.val) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hn : GA.regDim A I = GA.regDim pA (I.image f))
    (v : (pullbackOrientation tb O).fiber x) (ℓ : GA.ObsLine A.lab I ℤ) :
    e (I.image f) (tb x) y' hf' (pullbackFiber tb O x v) ((obsLineMap φ hφ hE).hom ℓ) =
      (interiorLineMap _ _ χ hχ hb hb' hn).hom
        (ec A pA f tb h hr O e I x y hf v ℓ) := by
  apply eq_of_heq
  refine (lhs_heq A pA f tb h hr O e I x y hf y' hy' hf' φ hφ0 hφ hE v ℓ).trans ?_
  set u := ec A pA f tb h hr O e I x y hf v ℓ with hu
  set hr1 := isR A pA f tb h hr with hhr1
  have hR : HEq ((interiorLineMap _ _ χ hχ hb hb' hn).hom u)
      (HA.pointMap ℤ y y' (GA.regDim A I) χ hχ
        ((eqToHom (GA.chartLine_of_not_bd A I y hb ℤ)).hom u)) :=
    (heq_eqToHom _ _).trans (heq_eqToHom _ _)
  refine (chartEq_heq_int hr1 rfl I y hb u).trans (HEq.trans ?_ hR.symm)
  exact reg_heq pA (upS A pA f tb h hr I)
    ⟨chi hr1 I, (chi hr1 I).continuous⟩ χ
    (fun z => by
      rw [hχ0 z]
      exact castSp_heq pA _ _)
    y (chi hr1 I y) y' (by
      rw [hy']
      exact castSp_heq pA _ _) _ (mapsTo_homeo _ _ _ rfl) hχ _

end Transport

/-! ### The change of coefficients -/

theorem refScalar {X Z ι μ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [DecidableEq ι] [Fintype ι] [DecidableEq μ]
    {d : ℤ} (A : GA.Atlas X ι d) (pA : GA.Atlas Z μ d) (f : ι → μ) (tb : X ≃ₜ Z)
    (h : ∀ I : Finset ι, A.charts.space I ≃ₜ pA.charts.space (I.image f))
    (hr : IsRestriction A.toPre pA.toPre f (fun x z => z = tb x) h)
    (R : Type) [CommRing R] (hu : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (he : GA.CompatibleIdentification pA ℤ O e) (hlo : GA.LocallyOrientable pA)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f)))
    (hm : ∀ I y, m I y = h I y) :
    GA.LocallyOrientable A ∧
    ∃ (O' : GA.OrientationSystem X R) (e' : GA.OrientationIdentification A R O')
      (_ : GA.CompatibleIdentification A R O' e')
      (θ : ∀ x : X, R ⊗[ℤ] O.fiber (tb x) ≃ₗ[R] O'.fiber x),
      (∀ x (I : Finset ι) (y : A.Regular I)
        (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
        (sx : R ⊗[ℤ] O.fiber (tb x)) (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R),
        RefValue A R pA O e f m (tb x) sx I y hy w c →
          (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom (e' I x y p (θ x sx) w) = c) ∧
      (∀ x (I : Finset ι) (y : A.Regular I)
        (_ : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I),
        ∃ w : GA.ObsLine A.lab I R, Function.Bijective (fun r : R => r • w) ∧
          ∀ sx : R ⊗[ℤ] O.fiber (tb x), ∃ c, RefValue A R pA O e f m (tb x) sx I y hy w c) := by
  have hloA : GA.LocallyOrientable A := locallyOrientable_ref A pA f tb h hr hlo
  obtain ⟨O', e', he'⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
      ι _ _ A R hu hloA
  refine ⟨hloA, O', e', he', ?_⟩
  have he_c := compatible_ec A pA f tb h hr O e he
  refine ⟨fun x => thetaO A R tb O (ec A pA f tb h hr O e) O' e' x, ?_, ?_⟩
  · intro x I y p hy sx w c hv
    obtain ⟨g0, r, hsx, y', hy'v, hf', hy', φ, hφ0, hφ, hd, χ, hχ0, hχ, hn, wz, cz, cR,
      h1, h2, h3, h4⟩ := hv
    obtain ⟨v, rfl⟩ : ∃ v, pullbackFiber tb O x v = g0 :=
      ⟨(psi tb O x).symm g0, (psi tb O x).apply_symm_apply g0⟩
    have hy'h : y'.val = h I y.val := hy'v.trans (hm I y.val)
    have hχh : ∀ z, (χ z).val = h I z.val := fun z => (hχ0 z).trans (hm I z.val)
    have hθ : thetaO A R tb O (ec A pA f tb h hr O e) O' e' x sx =
        thetaX A R (pullbackOrientation tb O) (ec A pA f tb h hr O e) O' e' x (r ⊗ₜ[ℤ] v) := by
      rw [hsx]
      exact thetaO_tcongr A R tb O (ec A pA f tb h hr O e) O' e' x (r ⊗ₜ[ℤ] v)
    have hχ' : χ = chiT A pA f tb h hr I :=
      ContinuousMap.ext fun z => Subtype.ext (hχh z)
    have hχy : χ y = y' := Subtype.ext ((hχh y).trans hy'h.symm)
    have hχo : Topology.IsOpenEmbedding χ := by
      rw [hχ']
      exact chiT_isOpenEmbedding' A pA f tb h hr I
    have hcz : cz = ec A pA f tb h hr O e I x y p v wz := by
      apply interiorLineMap_injective A pA χ hχ hy hy' hn hχo hχy
      refine h1.trans ?_
      exact interior_value A pA f tb h hr O e I x y p y' hy'h hf' hy hy' φ hφ0 hφ hd χ hχh hχ
        hn v wz
    have hbc := bc_spec ℤ R A I y (ec A pA f tb h hr O e I x y p v) wz w h2
    rw [hcz] at h3
    change (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
      (e' I x y p (thetaO A R tb O (ec A pA f tb h hr O e) O' e' x sx) w) = c
    rw [hθ, e_thetaX A R (pullbackOrientation tb O) (ec A pA f tb h hr O e) O' e' he_c he' x I y p,
      bcLin_tmul]
    refine Eq.trans ?_ h4.symm
    change (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
      (r • (bc ℤ R A I y (ec A pA f tb h hr O e I x y p v) w)) = r • cR
    rw [map_smul]
    exact congrArg (fun z => r • z) (chg_unique ℤ R _ _ _ _ _ (hbc.2 hy) h3)
  · intro x I y p hy
    obtain ⟨u, uR, huu, _, huR⟩ := obs_gen ℤ R A.lab I
    refine ⟨uR, huR, fun sx => ?_⟩
    obtain ⟨g0, hall⟩ := exists_tensor_gen (mF := inferInstance) A R I y
      (eAdd A (pullbackOrientation tb O) (ec A pA f tb h hr O e) x I y p)
    obtain ⟨r, hrr⟩ := hall ((tcongr R (psi tb O x)).symm sx)
    have hsx : sx = r ⊗ₜ[ℤ] pullbackFiber tb O x g0 := (LinearEquiv.symm_apply_eq _).mp hrr
    obtain ⟨φ, hφ0, hφ, hd⟩ := exists_phiT A pA f tb h hr I
    have hy' : (regT A pA f tb h hr I y).val ∉ pA.charts.bd (I.image f) := fun hh =>
      hy ((bdT A pA f tb h hr I y).2 hh)
    have hf' := footT A pA f tb h hr I x y p
    have hbc := bc_spec ℤ R A I y (ec A pA f tb h hr O e I x y p g0) u uR huu
    refine ⟨r • (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
        (bc ℤ R A I y (ec A pA f tb h hr O e I x y p g0) uR),
      pullbackFiber tb O x g0, r, hsx,
      regT A pA f tb h hr I y, (hm I y.val).symm, hf', hy', φ, hφ0, hφ, hd,
      chiT A pA f tb h hr I, fun z => (hm I z.val).symm,
      mapsTo_chiT A pA f tb h hr I y, regDimT A pA f tb h hr I,
      u, ec A pA f tb h hr O e I x y p g0 u, _, ?_, huu, hbc.2 hy, rfl⟩
    exact (interior_value A pA f tb h hr O e I x y p _ rfl hf' hy hy' φ hφ0 hφ hd
      (chiT A pA f tb h hr I) (fun _ => rfl) (mapsTo_chiT A pA f tb h hr I y)
      (regDimT A pA f tb h hr I) g0 u).symm

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral

end

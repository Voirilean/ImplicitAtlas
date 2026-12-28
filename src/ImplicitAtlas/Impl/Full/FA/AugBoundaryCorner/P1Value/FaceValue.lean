import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.FaceGerm
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.FaceLine

/-!
# The value of a face section is the boundary value of the upper section

If a value reference of the face atlas `X_{≤ τ0}` holds for the section value `d sx`, then the
boundary value reference of the atlas of `X_{≤ τ1}` holds for `sx` at the corresponding
boundary point, with the pushed forward class.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
open scoped TensorProduct Classical

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

/-- The face `X_{≤ τ0}` inside the boundary of `X_{≤ τ1}`, on regular loci. -/
def faceKappa (c : GeomContext) (t : FlowTriple c.P) (τ0 τ1 : c.F.X.Strata t) (h : τ0 ≤ τ1)
    (hlt : τ0 < τ1) (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t τ1)) :
    C((closedA c.data t h).Regular I,
      GA.BoundaryRegular (closedA c.data t (le_refl τ1)) I) where
  toFun z := ⟨⟨⟨z.val.val, le_trans z.val.property h⟩, z.property⟩, by
      change (c.subB.atlas t τ1).chartLevel I z.val.val < ⟨τ1, le_refl τ1⟩
      exact lt_of_le_of_lt z.val.property
        (show (⟨τ0, h⟩ : CornerStrata c.F.toFlowCategoryDiagram t τ1) < ⟨τ1, le_refl τ1⟩ from
          hlt)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    exact continuous_subtype_val.comp continuous_subtype_val

theorem faceKappa_injective (c : GeomContext) (t : FlowTriple c.P) (τ0 τ1 : c.F.X.Strata t)
    (h : τ0 ≤ τ1) (hlt : τ0 < τ1)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t τ1)) :
    Function.Injective (faceKappa c t τ0 τ1 h hlt I) := by
  intro a b hab
  have e : a.val.val = b.val.val :=
    congrArg (fun z : GA.BoundaryRegular (closedA c.data t (le_refl τ1)) I => z.val.val.val) hab
  exact Subtype.ext (Subtype.ext e)

theorem faceKappa_mapsTo (c : GeomContext) (t : FlowTriple c.P) (τ0 τ1 : c.F.X.Strata t)
    (h : τ0 ≤ τ1) (hlt : τ0 < τ1)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t τ1))
    (y : (closedA c.data t h).Regular I) :
    Set.MapsTo (faceKappa c t τ0 τ1 h hlt I) {y}ᶜ {faceKappa c t τ0 τ1 h hlt I y}ᶜ :=
  fun _ hz e => hz (faceKappa_injective c t τ0 τ1 h hlt I e)

theorem cornerAtlas_dim (c : GeomContext) (t : FlowTriple c.P) (τ1 s : c.F.X.Strata t)
    (hs : s ≤ τ1) :
    (c.subB.atlas t τ1).baseStrata.dim ⟨s, hs⟩ = cornerDim c.F.toFlowCategoryDiagram t s := by
  rw [c.subB.baseStrata_eq t τ1]
  change (c.F.toFlowCategoryDiagram.stratification t).dim s = _
  exact c.F.toFlowCategoryDiagram.stratification_dim _ _

theorem face_regDim (c : GeomContext) (t : FlowTriple c.P) (τ0 τ1 : c.F.X.Strata t)
    (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t τ0 τ1)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t τ1))
    (yb : GA.BoundaryRegular (closedA c.data t (le_refl τ1)) I) :
    GA.regDim (closedA c.data t hfi.1) I =
      GA.regDim (closedA c.data t (le_refl τ1)) I - 1 := by
  obtain ⟨m, hm, -⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.half_chart
    (closedA c.data t (le_refl τ1)) I yb.val yb.property
  have hcodim : cornerDim c.F.toFlowCategoryDiagram t τ0 =
      cornerDim c.F.toFlowCategoryDiagram t τ1 - 1 := by
    have := hfi.2.2
    unfold cornerDim
    push_cast [this]
    ring
  have h0 : GA.regDim (closedA c.data t hfi.1) I =
      (cornerDim c.F.toFlowCategoryDiagram t τ0 +
        (GA.dimE (c.subB.atlas t τ1).atlas.lab I : ℤ)).toNat :=
    congrArg (fun d : ℤ => (d + (GA.dimE (c.subB.atlas t τ1).atlas.lab I : ℤ)).toNat)
      (cornerAtlas_dim c t τ1 τ0 hfi.1)
  have h1 : GA.regDim (closedA c.data t (le_refl τ1)) I =
      (cornerDim c.F.toFlowCategoryDiagram t τ1 +
        (GA.dimE (c.subB.atlas t τ1).atlas.lab I : ℤ)).toNat :=
    congrArg (fun d : ℤ => (d + (GA.dimE (c.subB.atlas t τ1).atlas.lab I : ℤ)).toNat)
      (cornerAtlas_dim c t τ1 τ1 (le_refl τ1))
  omega

/-- Constructor of `BdValue`, stated for arbitrary augmentation data. -/
theorem bdValue_intro {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
    {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : AugmentationData A R) {t : FlowTriple Q} (s : D.X.Strata t)
    {κ : Type} [DecidableEq κ] {d' : ℤ} (pA : GA.Atlas (CornerSpace D t s) κ d')
    (O : GA.OrientationSystem (CornerSpace D t s) ℤ)
    (e : GA.OrientationIdentification pA ℤ O) (f : cornerIndex D A.index t s → κ)
    (m : ∀ I : Finset (cornerIndex D A.index t s),
      C((closedA data t (le_refl s)).charts.space I, pA.charts.space (I.image f)))
    (x : ↥(VA.closedStratum (A.atlas t s).baseStrata ⟨s, le_refl s⟩))
    (I : Finset (cornerIndex D A.index t s))
    (y : GA.BoundaryRegular (closedA data t (le_refl s)) I)
    (w : GA.ObsLine (closedA data t (le_refl s)).lab I R)
    (g : O.fiber x.val) (r : R) (y' : pA.Regular (I.image f)) (hy'v : y'.val = m I y.val.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base x.val))
    (hy' : y'.val ∈ pA.charts.bd (I.image f))
    (φ : C(GA.E (closedA data t (le_refl s)).lab I, GA.E pA.lab (I.image f)))
    (hφc : ∀ v (a : ↥I), HEq (φ v ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (v a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE (closedA data t (le_refl s)).lab I = GA.dimE pA.lab (I.image f))
    (χ : C(GA.BoundaryRegular (closedA data t (le_refl s)) I,
      GA.BoundaryRegular pA (I.image f)))
    (hχv : ∀ z, (χ z).val.val = m I z.val.val)
    (hχ : Set.MapsTo χ {(⟨y.val, y.property⟩ :
        GA.BoundaryRegular (closedA data t (le_refl s)) I)}ᶜ
      {(⟨y', hy'⟩ : GA.BoundaryRegular pA (I.image f))}ᶜ)
    (hn : GA.regDim (closedA data t (le_refl s)) I = GA.regDim pA (I.image f))
    (wz : GA.ObsLine (closedA data t (le_refl s)).lab I ℤ)
    (cz : GA.chartLine (closedA data t (le_refl s)) I y.val ℤ)
    (cR : GA.boundaryLine (closedA data t (le_refl s)) I y.val y.property R)
    (h1 : (boundaryLineMap _ _ χ y.property hy' hχ hn).hom cz =
      e (I.image f) x.val y' hf' g ((obsLineMap φ hφ hd).hom wz))
    (h2 : GA.IsCoeffClass R {0}ᶜ (GA.dimE (closedA data t (le_refl s)).lab I) wz w)
    (h3 : GA.IsCoeffClass R {(⟨y.val, y.property⟩ :
          GA.BoundaryRegular (closedA data t (le_refl s)) I)}ᶜ
        (GA.regDim (closedA data t (le_refl s)) I - 1)
        ((eqToHom (GA.chartLine_of_bd _ I y.val y.property ℤ)).hom cz) cR) :
    BdValue data s pA O e f m x (r ⊗ₜ[ℤ] g) I y w (r • cR) :=
  ⟨g, r, rfl, y', hy'v, hf', hy', φ, hφc, hφ, hd, χ, hχv, hχ, hn, wz, cz, cR, h1, h2, h3, rfl⟩

theorem face_value (c : GeomContext) (t : FlowTriple c.P) (τ0 τ1 : c.F.X.Strata t)
    (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t τ0 τ1) (hlt : τ0 < τ1)
    (x : c.F.X.obj t) (hx : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ τ0)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t τ1))
    (K : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t τ0))
    (hK : K = (I.image (Resolution.incIdx c.e t τ1)).image (restrIdx c.Atl.index hfi.1))
    (y0 : (closedA c.data t hfi.1).Regular I)
    (hy0 : y0.val ∉ (closedA c.data t hfi.1).charts.bd I)
    (χ0 : C((closedA c.data t hfi.1).Regular I, (c.Atl.atlas t τ0).atlas.Regular K))
    (hlev : ∀ z : (closedA c.data t hfi.1).Regular I,
      (c.Atl.atlas t τ1).chartLevel (I.image (Resolution.incIdx c.e t τ1))
        (c.hc t τ1 I z.val.val) ≤ ⟨τ0, hfi.1⟩)
    (hχ0 : ∀ z, HEq (χ0 z).val (c.Atl.identification.restr t τ0 τ1 hfi.1
      (I.image (Resolution.incIdx c.e t τ1)) ⟨c.hc t τ1 I z.val.val, hlev z⟩))
    (hχm : Set.MapsTo χ0 {y0}ᶜ {χ0 y0}ᶜ)
    (hy0' : (χ0 y0).val ∉ (c.Atl.atlas t τ0).atlas.charts.bd K)
    (foot0 : GA.Foot (c.Atl.atlas t τ0).atlas.transitions ∅ K (χ0 y0).val
      ((c.Atl.atlas t τ0).atlas.base ⟨x, hx⟩))
    (hn0 : GA.regDim (closedA c.data t hfi.1) I = GA.regDim (c.Atl.atlas t τ0).atlas K)
    (φ0 : C(GA.E (closedA c.data t hfi.1).lab I, GA.E (c.Atl.atlas t τ0).atlas.lab K))
    (hφ0 : ∀ v (a : ↥I) (hm : restrIdx c.Atl.index hfi.1 (Resolution.incIdx c.e t τ1 a.1) ∈ K),
      HEq (φ0 v ⟨_, hm⟩) (v a))
    (hφ0m : Set.MapsTo φ0 {0}ᶜ {0}ᶜ)
    (hd0 : GA.dimE (closedA c.data t hfi.1).lab I = GA.dimE (c.Atl.atlas t τ0).atlas.lab K)
    (g0 : ↥((c.ω.O t τ0).fiber ⟨x, hx⟩))
    (cz0 : GA.chartLine (closedA c.data t hfi.1) I y0 ℤ)
    (wz0 : GA.ObsLine (closedA c.data t hfi.1).lab I ℤ)
    (heq : (interiorLineMap _ _ χ0 hχm hy0 hy0' hn0).hom cz0 =
      c.ω.isOrientation t τ0 K ⟨x, hx⟩ (χ0 y0) foot0 g0 ((obsLineMap φ0 hφ0m hd0).hom wz0))
    (w : GA.ObsLine (closedA c.data t hfi.1).lab I c.R)
    (cR0 : GA.interiorLine (closedA c.data t hfi.1) I y0 c.R)
    (hw : GA.IsCoeffClass c.R {0}ᶜ (GA.dimE (closedA c.data t hfi.1).lab I) wz0 w)
    (hcR : GA.IsCoeffClass c.R {y0}ᶜ (GA.regDim (closedA c.data t hfi.1) I)
      ((eqToHom (GA.chartLine_of_not_bd _ I y0 hy0 ℤ)).hom cz0) cR0) :
    ∃ (g1 : ↥((c.ω.O t τ1).fiber ⟨x, hx.trans hfi.1⟩))
      (_ : c.ω.boundaryIso t τ1 τ0 hfi x hx g1 = g0)
      (hdeg : GA.regDim (closedA c.data t hfi.1) I =
        GA.regDim (closedA c.data t (le_refl τ1)) I - 1),
      ∀ r : c.R,
        BdValue c.data τ1 (c.Atl.atlas t τ1).atlas (c.ω.O t τ1) (c.ω.isOrientation t τ1)
          (Resolution.incIdx c.e t τ1)
          (fun J => ⟨fun z => c.hc t τ1 J z.val,
            (c.hc t τ1 J).continuous.comp continuous_subtype_val⟩)
          ⟨⟨x, hx.trans hfi.1⟩, by
            change (c.subB.atlas t τ1).baseStrata.level ⟨x, hx.trans hfi.1⟩ ≤ ⟨τ1, le_refl τ1⟩
            exact ((c.subB.atlas t τ1).baseStrata.level ⟨x, hx.trans hfi.1⟩).2⟩
          (r ⊗ₜ[ℤ] g1) I (faceKappa c t τ0 τ1 hfi.1 hlt I y0) w
          (r • (show GA.boundaryLine (closedA c.data t (le_refl τ1)) I
              (faceKappa c t τ0 τ1 hfi.1 hlt I y0).val
              (faceKappa c t τ0 τ1 hfi.1 hlt I y0).property c.R from
            castL (R := c.R) (faceKappa c t τ0 τ1 hfi.1 hlt I y0) hdeg
              (HA.pointMap c.R y0 (faceKappa c t τ0 τ1 hfi.1 hlt I y0)
                (GA.regDim (closedA c.data t hfi.1) I) (faceKappa c t τ0 τ1 hfi.1 hlt I)
                (faceKappa_mapsTo c t τ0 τ1 hfi.1 hlt I y0) cR0))) := by
  subst hK
  have hdeg := face_regDim c t τ0 τ1 hfi I (faceKappa c t τ0 τ1 hfi.1 hlt I y0)
  let g1 : ↥((c.ω.O t τ1).fiber ⟨x, hx.trans hfi.1⟩) :=
    (c.ω.boundaryIso t τ1 τ0 hfi x hx).symm g0
  have hg1 : c.ω.boundaryIso t τ1 τ0 hfi x hx g1 = g0 :=
    (c.ω.boundaryIso t τ1 τ0 hfi x hx).apply_symm_apply g0
  refine ⟨g1, hg1, hdeg, fun r => ?_⟩
  obtain ⟨j, -, hj, foot1, H⟩ := germ_face c t τ0 τ1 hfi x hx
    (I.image (Resolution.incIdx c.e t τ1)) (χ0 y0) hy0' foot0
  have htop : ∀ u : CornerStrata c.F.toFlowCategoryDiagram t τ1, u ≤ ⟨τ1, le_refl τ1⟩ :=
    fun u => u.2
  have hbdry : (c.subB.atlas t τ1).baseStrata.boundary = {u | u < ⟨τ1, le_refl τ1⟩} := by
    rw [c.subB.baseStrata_eq t τ1]; rfl
  have hdim : (c.subB.atlas t τ1).baseStrata.dim ⟨τ1, le_refl τ1⟩ =
      cornerDim c.F.toFlowCategoryDiagram t τ1 := cornerAtlas_dim c t τ1 τ1 (le_refl τ1)
  obtain ⟨χ1, hχ1v⟩ : ∃ χ1 : C(GA.BoundaryRegular (closedA c.data t (le_refl τ1)) I,
      GA.BoundaryRegular (c.Atl.atlas t τ1).atlas (I.image (Resolution.incIdx c.e t τ1))),
      ∀ z, (χ1 z).val.val = c.hc t τ1 I z.val.val.val :=
    ⟨chiB (c.subB.atlas t τ1) (c.data.valid t τ1) ⟨τ1, le_refl τ1⟩ hbdry
      (c.Atl.atlas t τ1).atlas (Resolution.incIdx c.e t τ1) (c.hc t τ1) (c.restriction t τ1) I,
      fun _ => rfl⟩
  have hn1 : GA.regDim (closedA c.data t (le_refl τ1)) I =
      GA.regDim (c.Atl.atlas t τ1).atlas (I.image (Resolution.incIdx c.e t τ1)) :=
    regDimT (c.subB.atlas t τ1) (c.data.valid t τ1) ⟨τ1, le_refl τ1⟩ htop hbdry hdim
      (c.Atl.atlas t τ1).atlas (Resolution.incIdx c.e t τ1) (c.hc t τ1) (c.restriction t τ1) I
  have hphi : ∃ φ1 : C(GA.E (closedA c.data t hfi.1).lab I,
      GA.E (c.Atl.atlas t τ1).atlas.lab (I.image (Resolution.incIdx c.e t τ1))),
      (∀ w (a : ↥I), HEq (φ1 w ⟨Resolution.incIdx c.e t τ1 a.1,
          Finset.mem_image_of_mem _ a.2⟩) (w a)) ∧
      Set.MapsTo φ1 {0}ᶜ {0}ᶜ ∧
      GA.dimE (closedA c.data t hfi.1).lab I =
        GA.dimE (c.Atl.atlas t τ1).atlas.lab (I.image (Resolution.incIdx c.e t τ1)) :=
    exists_phi (c.subB.atlas t τ1) (c.data.valid t τ1) ⟨τ1, le_refl τ1⟩ htop hbdry hdim
      (c.Atl.atlas t τ1).atlas (Resolution.incIdx c.e t τ1) (c.hc t τ1) (c.restriction t τ1) I
  obtain ⟨φ1, hφ1c, hφ1m, hd1⟩ := hphi
  have hsq : ∀ z, j (χ0 z) = χ1 (faceKappa c t τ0 τ1 hfi.1 hlt I z) := by
    intro z
    refine Subtype.ext (Subtype.ext ?_)
    rw [hj, hχ1v]
    have e1 : (χ0 z).val = c.Atl.identification.restr t τ0 τ1 hfi.1
        (I.image (Resolution.incIdx c.e t τ1)) ⟨c.hc t τ1 I z.val.val, hlev z⟩ :=
      eq_of_heq (hχ0 z)
    rw [e1, Homeomorph.symm_apply_apply]
    rfl
  have hχ1inj : Function.Injective χ1 := by
    intro a b hab
    have e1 : (χ1 a).val.val = (χ1 b).val.val :=
      congrArg (fun q : GA.BoundaryRegular (c.Atl.atlas t τ1).atlas
        (I.image (Resolution.incIdx c.e t τ1)) => q.val.val) hab
    rw [hχ1v, hχ1v] at e1
    exact Subtype.ext (Subtype.ext (Subtype.ext ((c.hc t τ1 I).injective e1)))
  have hjinj : Function.Injective j := by
    intro a b hab
    have e1 : (j a).val.val = (j b).val.val :=
      congrArg (fun q : GA.BoundaryRegular (c.Atl.atlas t τ1).atlas
        (I.image (Resolution.incIdx c.e t τ1)) => q.val.val) hab
    rw [hj, hj] at e1
    exact Subtype.ext ((c.Atl.identification.restr t τ0 τ1 hfi.1 _).symm.injective
      (Subtype.ext e1))
  have hχ1m : Set.MapsTo χ1 {faceKappa c t τ0 τ1 hfi.1 hlt I y0}ᶜ {j (χ0 y0)}ᶜ :=
    fun z hz e => hz (hχ1inj (e.trans (hsq y0)))
  have hjm : Set.MapsTo j {χ0 y0}ᶜ {j (χ0 y0)}ᶜ := fun z hz e => hz (hjinj e)
  have hr := c.Atl.identification.restr_isRestriction t τ0 τ1 hfi.1
  obtain ⟨φ10, hobs, hpush⟩ := face_obs (closedA c.data t hfi.1).lab
    (c.Atl.atlas t τ1).atlas.lab (c.Atl.atlas t τ0).atlas.lab (Resolution.incIdx c.e t τ1)
    (restrIdx c.Atl.index hfi.1) hr.1 hr.2.1 I φ1 hφ1c φ0 hφ0 hφ1m hφ0m hd1 hd0 wz0
  have HG := H φ10 hobs g1 ((obsLineMap φ1 hφ1m hd1).hom wz0)
    ((obsLineMap φ0 hφ0m hd0).hom wz0) hpush
  rw [hg1, ← heq] at HG
  obtain ⟨cz1, hz1, hz2⟩ := face_line (closedA c.data t hfi.1) (closedA c.data t (le_refl τ1))
    (c.Atl.atlas t τ0).atlas (c.Atl.atlas t τ1).atlas I
    ((I.image (Resolution.incIdx c.e t τ1)).image (restrIdx c.Atl.index hfi.1))
    (I.image (Resolution.incIdx c.e t τ1)) y0 (faceKappa c t τ0 τ1 hfi.1 hlt I y0) (χ0 y0)
    (j (χ0 y0)) hy0 hy0' (faceKappa c t τ0 τ1 hfi.1 hlt I) χ0 χ1 j hsq
    (faceKappa_mapsTo c t τ0 τ1 hfi.1 hlt I y0) hχm hχ1m hjm hdeg hn0 hn1 cz0 _
    (c.ω.isOrientation t τ1 (I.image (Resolution.incIdx c.e t τ1)) ⟨x, hx.trans hfi.1⟩
      (j (χ0 y0)).val foot1 g1 ((obsLineMap φ1 hφ1m hd1).hom wz0)) rfl HG c.R cR0 hcR
  have hbase : (j (χ0 y0)).val.val = c.hc t τ1 I y0.val.val := by
    rw [hsq y0, hχ1v]
    rfl
  exact bdValue_intro c.data τ1 (c.Atl.atlas t τ1).atlas (c.ω.O t τ1) (c.ω.isOrientation t τ1)
    (Resolution.incIdx c.e t τ1)
    (fun J => ⟨fun z => c.hc t τ1 J z.val, (c.hc t τ1 J).continuous.comp continuous_subtype_val⟩)
    ⟨⟨x, hx.trans hfi.1⟩, ((c.subB.atlas t τ1).baseStrata.level ⟨x, hx.trans hfi.1⟩).2⟩
    I (faceKappa c t τ0 τ1 hfi.1 hlt I y0) w g1 r
    (j (χ0 y0)).val hbase foot1 (j (χ0 y0)).property φ1 hφ1c hφ1m hd1 χ1 hχ1v hχ1m hn1
    wz0 cz1 _ hz1 hw hz2

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

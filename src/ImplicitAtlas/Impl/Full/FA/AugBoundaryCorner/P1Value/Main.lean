import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.Algebra
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic

/-!
# The `p = 1` case of the corner value lemma (Pardon (7.3.3))

Proof of `ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts.P1Statement`
(`XT3_FLOER_AUG_BDRY_CORNER_VALUE_P1`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

private theorem image_image_restr (c : GeomContext) (t : FlowTriple c.P)
    {s s' : c.F.X.Strata t} (h : s ≤ s')
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t s')) :
    (I.image (restrIdx c.subB.index h)).image (Resolution.incIdx c.e t s) =
      I.image (fun a => Resolution.incIdx c.e t s (restrIdx c.subB.index h a)) := by
  rw [Finset.image_image]
  rfl

private theorem spaceCast_heq_aux {ι : Type} {L : GA.Labels.{0, 0} ι}
    (C : GA.Charts.{0, 0, 0} L) {I J : Finset ι} (e : I = J) (y : C.space I) :
    HEq (spaceCast C e y) y := by
  subst e
  exact HEq.rfl

private theorem spaceCast_continuous {ι : Type} {L : GA.Labels.{0, 0} ι}
    (C : GA.Charts.{0, 0, 0} L) {I J : Finset ι} (e : I = J) :
    Continuous (spaceCast C e) := by
  subst e
  exact continuous_id

/-- **The case `p = 1` of the corner value lemma** (Pardon, (7.3.3)). -/
theorem proved : P1Statement := by
  intro c t h u W hW β κ hβ _hclos _hp τ hτ hc x hlevel u0
  let top := c.top t h
  let τ0 := τ 0
  have hlt : τ0 < top := by
    change τ 0 < c.top t h
    rw [← hτ]
    exact τ.strictMono (by decide : (0 : Fin 2) < Fin.last 1)
  have hcodim_top : top.codim = 0 := c.codim_top t h
  have hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t τ0 top :=
    ⟨hlt.le,
      ImplicitAtlas.Full.FA.AugBoundaryCorner.CoherenceFace.elementary_of_codim hlt.le
        (by change (τ 0).codim = top.codim + 1; omega),
      by change (τ 0).codim = top.codim + 1; omega⟩
  have hbase : ∀ (s : c.F.X.Strata t) (z : CornerSpace c.F.toFlowCategoryDiagram t s),
      ((c.subB.atlas t s).baseStrata.level z).val =
        (c.F.toFlowCategoryDiagram.stratification t).level z.val := fun s z =>
    congrArg (fun S => (S.level z).val) (c.subB.baseStrata_eq t s)
  have hx : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ τ0 := x.val.property
  have hx_eq : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val = τ0 :=
    (hbase τ0 x.val).symm.trans (congrArg Subtype.val hlevel)
  let x0 : ↥(closedStratum (c.subB.atlas t top).baseStrata ⟨τ0, hfi.1⟩) :=
    ⟨⟨x.val.val, hx.trans hfi.1⟩, by rw [c.subB.baseStrata_eq t top]; exact hx⟩
  let x1 : ↥(closedStratum (c.subB.atlas t top).baseStrata ⟨top, le_refl top⟩) :=
    ⟨⟨x.val.val, hx.trans hfi.1⟩, by rw [c.subB.baseStrata_eq t top]; exact hx.trans hfi.1⟩
  have h01 : x0.val = x1.val := rfl
  have hx0_lev : (c.subB.atlas t top).baseStrata.level x0.val = ⟨τ0, hfi.1⟩ :=
    Subtype.ext ((hbase top x0.val).trans hx_eq)
  have hx1_lev : (c.subB.atlas t top).baseStrata.level x1.val = ⟨τ0, hfi.1⟩ := hx0_lev
  -- Step 1: Algebraic projections of `BetaEq`
  obtain ⟨zl, hzl⟩ := beta_eq_p1_closed c t h W β κ hβ τ hτ hc hfi x0 hx0_lev
  obtain ⟨Wx0, hWx0, hres_Wx0⟩ :=
    beta_eq_top c t h W β κ hβ τ hτ hc hfi hlt x0 x1 h01 hx1_lev
  -- Step 2: Pin `ptVal` of `Wx0` at `x1` using `augConeScalar` + `hW x1`
  obtain ⟨hloC, O', e', he', Φ, θ, -, -, hθB, -, hgenB⟩ :=
    augConeScalar c.data top (c.Atl.atlas t top).atlas (c.ω.O t top) (c.ω.isOrientation t top)
      (c.ω.orientationCompatible t top) (c.ω.locallyOrientable t top)
      (Resolution.incIdx c.e t top) (c.hc t top) (c.restriction t top)
  obtain ⟨-, ⟨ja1, hja1, -⟩⟩ := ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved _ _ _
    (closedA c.data t (le_refl top)) c.R (c.data.units t top) O' hloC u e' he'
  let φ1 := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.cone_data
    (closedA c.data t (le_refl top)) c.R (c.data.units t top)
  let sx1 : c.R ⊗[ℤ] ↥((c.ω.O t top).fiber x1.val) :=
    GA.sectionValue (c.ω.O t top) c.R x1.val (c.sigma t h)
  have hval_sec :
      valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x1 (Set.mem_univ x1)
        (coneSection (closedA c.data t (le_refl top)) c.R (c.data.units t top) φ1 O' ja1 W) =
      θ x1 sx1 := by
    obtain ⟨I, y, hyreg, p⟩ := (closedA c.data t (le_refl top)).cover x1
    have hx1_bd : x1 ∈ (closedA c.data t (le_refl top)).boundary := by
      change (c.subB.atlas t top).chartLevel ∅ ((c.subB.atlas t top).atlas.base x1.val) <
        ⟨top, le_refl top⟩
      rw [(c.subB.atlas t top).agree.2.1, hx1_lev]
      exact hlt
    have hybd : y ∈ (closedA c.data t (le_refl top)).charts.bd I :=
      ((closedA c.data t (le_refl top)).compatible.2.2.2.2.2.2 ∅ I y
        ((closedA c.data t (le_refl top)).base x1) p).2 hx1_bd
    let yb : GA.BoundaryRegular (closedA c.data t (le_refl top)) I := ⟨⟨y, hyreg⟩, hybd⟩
    obtain ⟨w, hw_bij, hcc_ex⟩ := hgenB x1 I yb p
    obtain ⟨cc, hcc⟩ := hcc_ex sx1
    have h1 := ((AugConePin.isConeValueAt_iff (closedA c.data t (le_refl top)) c.R
      (c.data.units t top) φ1 O' u e' ja1 W he' hloC hja1 x1 _ _).1 (hW x1)).2 I yb p w cc hcc
    have h2 := hθB x1 I yb p sx1 w cc hcc
    have h3 : e' I x1 yb.val p
        (valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x1 (Set.mem_univ x1)
          (coneSection (closedA c.data t (le_refl top)) c.R (c.data.units t top) φ1 O' ja1 W)) w =
        e' I x1 yb.val p (θ x1 sx1) w := by
      have hcancel : ∀ {M₁ M₂ : ModuleCat c.R} (he : M₁ = M₂) (a b : M₁),
          (eqToHom he).hom a = (eqToHom he).hom b → a = b := by
        rintro M _ rfl a b hab; exact hab
      exact hcancel _ _ _ (h1.trans h2.symm)
    apply (e' I x1 yb.val p).injective
    refine LinearMap.ext fun w' => ?_
    obtain ⟨r, rfl⟩ := hw_bij.2 w'
    rw [map_smul, map_smul, h3]
  have hval : ptVal (closedA c.data t (le_refl top)) c.R (c.data.units t top) φ1 O' ja1 x1
      (((HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl top)) c.R
        (c.data.units t top)).app (pointK x1))).homologyπ 0).hom Wx0) = θ x1 sx1 := by
    have hvs := AugConePin.valueAt_coneSection (closedA c.data t (le_refl top)) c.R
      (c.data.units t top) φ1 O' ja1 W x1 Wx0 hres_Wx0
    exact hvs.symm.trans hval_sec
  -- Step 3: Apply `face_step` on `closedA c.data t hfi.1`
  let uP : GA.NormalProductLaws (closedA c.data t hfi.1) c.R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
      _ _ _ (closedA c.data t hfi.1) c.R
  let fu : cornerIndex c.F.toFlowCategoryDiagram c.subB.index t top →
      cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t τ0 :=
    fun a => Resolution.incIdx c.e t τ0 (restrIdx c.subB.index hfi.1 a)
  let mu : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t top),
      C((closedA c.data t hfi.1).charts.space I,
        (c.Atl.atlas t τ0).atlas.charts.space (I.image fu)) := fun I =>
    ⟨fun y => spaceCast (c.Atl.atlas t τ0).atlas.charts (image_image_restr c t hfi.1 I)
        (c.hc t τ0 (I.image (restrIdx c.subB.index hfi.1))
          (c.data.ident.restr t τ0 top hfi.1 I ⟨y.val, y.property⟩)),
      (spaceCast_continuous _ _).comp ((c.hc t τ0 _).continuous.comp
        ((c.data.ident.restr t τ0 top hfi.1 I).continuous.comp
          (continuous_subtype_val.subtype_mk _)))⟩
  have hmu : ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t top))
      (y : (closedA c.data t hfi.1).charts.space I)
      (hl : (c.Atl.atlas t top).chartLevel (I.image (Resolution.incIdx c.e t top))
        (c.hc t top I y.val) ≤ ⟨τ0, hfi.1⟩),
      HEq (mu I y) (c.Atl.identification.restr t τ0 top hfi.1
        (I.image (Resolution.incIdx c.e t top)) ⟨c.hc t top I y.val, hl⟩) := fun I y hl =>
    (spaceCast_heq_aux _ _ _).trans (c.hc_restr t τ0 top hfi.1 I y.val y.property hl)
  let sx0 : c.R ⊗[ℤ] ↥((c.ω.O t τ0).fiber x.val) :=
    cornerSign c t 1 • ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h 1 τ hτ x.val)
  have hs01 : ∀ (r : c.R) (g1 : ↥((c.ω.O t top).fiber x1.val)),
      r ⊗ₜ[ℤ] c.ω.boundaryIso t top τ0 hfi x1.val.val hx g1 = sx0 →
        r ⊗ₜ[ℤ] g1 = (-1 : c.R) • sx1 := by
    intro r g1 hrg
    have hcs : cornerSection c t h 1 τ hτ x.val =
        c.ω.boundaryIso t top τ0 hfi x1.val.val hx (c.ω.ω t h x1.val) := by
      change c.ω.d t (τ (Fin.succ 0))
        (cornerSection c t h 0 ((Fin.succOrderEmb 1).trans τ) hτ) τ0 _ x.val.val hx = _
      have hsucc : τ (Fin.succ 0) = top := hτ
      have key : ∀ (b : c.F.X.Strata t) (hb : b = top) (h_le : τ0 ≤ b)
          (h_fi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t τ0 b)
          (h_sec : ∀ z : CornerSpace c.F.toFlowCategoryDiagram t b, ↥((c.ω.O t b).fiber z)),
          (∀ z : CornerSpace c.F.toFlowCategoryDiagram t b,
            HEq (h_sec z) (c.ω.ω t h ⟨z.val, hb ▸ z.property⟩)) →
          c.ω.d t b h_sec τ0 h_le x.val.val hx =
            c.ω.boundaryIso t top τ0 hfi x1.val.val hx (c.ω.ω t h x1.val) := by
        rintro b rfl _ _ h_sec hh
        rw [c.ω.boundaryReadout t top τ0 hfi h_sec x1.val.val hx]
        congr 1
        exact eq_of_heq (hh x1.val)
      have h0_heq : ∀ (s : c.F.X.Strata t) (e : s = FModule.Strata.top c.F.X t h)
          (z : CornerSpace c.F.toFlowCategoryDiagram t s),
          HEq ((e ▸ c.ω.ω t h) z) (c.ω.ω t h ⟨z.val, e ▸ z.property⟩) := by
        rintro _ rfl z; exact HEq.rfl
      refine key (τ (Fin.succ 0)) hsucc _ (hsucc.symm ▸ hfi) _ (fun z => h0_heq (τ (Fin.succ 0)) hsucc z)
    have hsign : cornerSign c t 1 = -((t.vdim.negOnePow : ℤˣ) : ℤ) := by
      unfold cornerSign
      norm_num
    have hsx1_eq : sx1 = ((t.vdim.negOnePow : ℤˣ) : ℤ) • ((1 : c.R) ⊗ₜ[ℤ] c.ω.ω t h x1.val) := rfl
    let E' : (c.R ⊗[ℤ] ↥((c.ω.O t top).fiber x1.val)) ≃ₗ[ℤ]
        (c.R ⊗[ℤ] ↥((c.ω.O t τ0).fiber ⟨x1.val.val, hx⟩)) :=
      TensorProduct.congr (LinearEquiv.refl ℤ c.R) (c.ω.boundaryIso t top τ0 hfi x1.val.val hx)
    apply E'.injective
    have hL : E' (r ⊗ₜ[ℤ] g1) = r ⊗ₜ[ℤ] c.ω.boundaryIso t top τ0 hfi x1.val.val hx g1 := rfl
    have hR : E' ((-1 : c.R) • sx1) = sx0 := by
      rw [hsx1_eq, neg_one_smul, map_neg, map_zsmul]
      change -( ((t.vdim.negOnePow : ℤˣ) : ℤ) •
        ((1 : c.R) ⊗ₜ[ℤ] c.ω.boundaryIso t top τ0 hfi x1.val.val hx (c.ω.ω t h x1.val)) ) = _
      change _ = cornerSign c t 1 • ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h 1 τ hτ x.val)
      rw [hsign, hcs, neg_zsmul]
    exact hL.trans (hrg.trans hR.symm)
  have hface_val := face_step c t τ0 top hfi hlt x0 x1 h01 hx uP u O' e' he' hloC φ1 ja1 hja1
    sx1 (θ x1) (hθB x1) zl (-1 : c.R) (by ring) Wx0 (by rw [hzl]; exact hWx0) hval mu hmu sx0 hs01
  have hhas : HasRefValueAt (closedA c.data t hfi.1) c.R (c.data.units t top) uP
      (c.Atl.atlas t τ0).atlas (c.ω.O t τ0) (c.ω.isOrientation t τ0) fu mu x0 x.val sx0
      (cornerComponentTop c t h τ hτ hc hfi.1 β) :=
    ⟨zl, hzl, hface_val⟩
  -- Step 4: Transport along `extendMap` via `ExtendMapValueStatement`
  obtain ⟨z, hz_eq, hz_val⟩ := ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.proved.2.1
    c.data τ0 top hfi.1 (c.Atl.atlas t τ0).atlas (c.ω.O t τ0) (c.ω.isOrientation t τ0)
    (c.ω.orientationCompatible t τ0) (c.ω.locallyOrientable t τ0)
    (Resolution.incIdx c.e t τ0)
    (fun I => ⟨fun y => c.hc t τ0 I y.val,
      (c.hc t τ0 I).continuous.comp continuous_subtype_val⟩)
    (ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.proved.2.2.2 c t τ0)
    fu mu (fun _ => rfl)
    (fun I y => spaceCast_heq_aux _ _ _)
    x0 x rfl hx0_lev sx0 uP u0 (cornerComponentTop c t h τ hτ hc hfi.1 β) hhas
  refine ⟨z, ?_, hz_val⟩
  rw [hz_eq, extendMap_cornerComponentTop c t h τ hτ hc hfi.1 β]

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

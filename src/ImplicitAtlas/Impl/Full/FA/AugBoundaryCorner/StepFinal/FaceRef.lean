/-
Boundary-to-interior reference value comparison for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_FINAL`:
for a codimension-one incidence `s0 < s1 ≤ u` and canonical reference maps `mu0`, `mu1`, converts
a `RefValue` witness on `closedA c.data t hs0` for `(σ * r1) ⊗ₜ boundaryIso g1` into a
`RefBdValue` witness on `closedA c.data t hs1` for `r1 ⊗ₜ g1` at the pushed-forward boundary point.
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal.Slice
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Sheaf
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Transfer

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction
open scoped TensorProduct Classical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal

/-! ### Abstract line and obstruction pushforward lemmas -/

theorem pointMap_two {U V W : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] (u : U) (v : V) (w : W) {n m : ℕ} (h : n = m) (f : C(U, V))
    (g : C(V, W)) (F : C(U, W)) (hF : ∀ z, g (f z) = F z) (hf : Set.MapsTo f {u}ᶜ {v}ᶜ)
    (hg : Set.MapsTo g {v}ᶜ {w}ᶜ) (hF' : Set.MapsTo F {u}ᶜ {w}ᶜ) (a : HA.pointH ℤ u n) :
    HEq (HA.pointMap ℤ v w m g hg (castL v h (HA.pointMap ℤ u v n f hf a)))
      (HA.pointMap ℤ u w n F hF' a) := by
  subst h
  have e : F = g.comp f := ContinuousMap.ext fun z => (hF z).symm
  subst e
  apply heq_of_eq
  change HA.pointMap ℤ v w n g hg (HA.pointMap ℤ u v n f hf a) = _
  rw [HA.Impl.LocalCross.pointMap_comp]

theorem face_line {X01 X1 Z0 Z1 : Type} [TopologicalSpace X01] [CompactSpace X01] [T2Space X01]
    [TopologicalSpace X1] [CompactSpace X1] [T2Space X1]
    [TopologicalSpace Z0] [CompactSpace Z0] [T2Space Z0]
    [TopologicalSpace Z1] [CompactSpace Z1] [T2Space Z1]
    {ι μ ν : Type} [DecidableEq ι] [DecidableEq μ] [DecidableEq ν] {d01 d1 e0 e1 : ℤ}
    (A01 : GA.Atlas X01 ι d01) (A1 : GA.Atlas X1 ι d1) (pA0 : GA.Atlas Z0 μ e0)
    (pA1 : GA.Atlas Z1 ν e1) (I : Finset ι) (K : Finset μ) (I' : Finset ν)
    (y0 : A01.Regular I) (yb : GA.BoundaryRegular A1 I) (y0' : pA0.Regular K)
    (yb' : GA.BoundaryRegular pA1 I') (hy0 : y0.val ∉ A01.charts.bd I)
    (hy0' : y0'.val ∉ pA0.charts.bd K) (κ : C(A01.Regular I, GA.BoundaryRegular A1 I))
    (χ0 : C(A01.Regular I, pA0.Regular K))
    (χ1 : C(GA.BoundaryRegular A1 I, GA.BoundaryRegular pA1 I'))
    (j : C(pA0.Regular K, GA.BoundaryRegular pA1 I')) (hsq : ∀ z, j (χ0 z) = χ1 (κ z))
    (hκm : Set.MapsTo κ {y0}ᶜ {yb}ᶜ) (hχ0m : Set.MapsTo χ0 {y0}ᶜ {y0'}ᶜ)
    (hχ1m : Set.MapsTo χ1 {yb}ᶜ {yb'}ᶜ) (hjm : Set.MapsTo j {y0'}ᶜ {yb'}ᶜ)
    (hdeg : GA.regDim A01 I = GA.regDim A1 I - 1) (hn0 : GA.regDim A01 I = GA.regDim pA0 K)
    (hn1 : GA.regDim A1 I = GA.regDim pA1 I')
    (cz0 : GA.chartLine A01 I y0 ℤ) (v0 : GA.chartLine pA0 K y0' ℤ)
    (v1 : GA.chartLine pA1 I' yb'.val ℤ)
    (heq : (interiorLineMap A01 pA0 χ0 hχ0m hy0 hy0' hn0).hom cz0 = v0)
    (HG : ∀ h : Set.MapsTo j {y0'}ᶜ {yb'}ᶜ,
      HEq (HA.pointMap ℤ y0' yb' (GA.regDim pA0 K) j h (intPart y0' hy0' v0))
        (bdPart yb'.val yb'.property v1))
    (R : Type) [CommRing R] (cR0 : HA.pointH R y0 (GA.regDim A01 I))
    (hcR : GA.IsCoeffClass R {y0}ᶜ (GA.regDim A01 I) (intPart y0 hy0 cz0) cR0) :
    ∃ cz1 : GA.chartLine A1 I yb.val ℤ,
      (boundaryLineMap A1 pA1 χ1 (y := yb.val) (y' := yb'.val) yb.property yb'.property
        hχ1m hn1).hom cz1 = v1 ∧
      GA.IsCoeffClass R {yb}ᶜ (GA.regDim A1 I - 1)
        ((eqToHom (GA.chartLine_of_bd A1 I yb.val yb.property ℤ)).hom cz1)
        (castL (R := R) yb hdeg (HA.pointMap R y0 yb (GA.regDim A01 I) κ hκm cR0)) := by
  have e1 : (eqToHom (GA.chartLine_of_bd A1 I yb.val yb.property ℤ)).hom
      ((eqToHom (GA.chartLine_of_bd A1 I yb.val yb.property ℤ).symm).hom
        (castL (R := ℤ) yb hdeg
          (HA.pointMap ℤ y0 yb (GA.regDim A01 I) κ hκm (intPart y0 hy0 cz0)))) =
      castL (R := ℤ) yb hdeg
        (HA.pointMap ℤ y0 yb (GA.regDim A01 I) κ hκm (intPart y0 hy0 cz0)) :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction.eqToHom_cancel' _ _
  refine ⟨(eqToHom (GA.chartLine_of_bd A1 I yb.val yb.property ℤ).symm).hom
    (castL (R := ℤ) yb hdeg
      (HA.pointMap ℤ y0 yb (GA.regDim A01 I) κ hκm (intPart y0 hy0 cz0))), ?_, ?_⟩
  · apply bdPart_injective pA1 yb'.val yb'.property
    apply eq_of_heq
    rw [bdPart_boundaryLineMap]
    refine (castL_heq _ _ _).trans ?_
    have e1' : bdPart yb.val yb.property
        ((eqToHom (GA.chartLine_of_bd A1 I yb.val yb.property ℤ).symm).hom
          (castL (R := ℤ) yb hdeg
            (HA.pointMap ℤ y0 yb (GA.regDim A01 I) κ hκm (intPart y0 hy0 cz0)))) =
        castL (R := ℤ) yb hdeg
          (HA.pointMap ℤ y0 yb (GA.regDim A01 I) κ hκm (intPart y0 hy0 cz0)) := e1
    rw [e1']
    have eL := pointMap_two y0 yb yb' hdeg κ χ1 (χ1.comp κ) (fun _ => rfl) hκm hχ1m
      (hχ1m.comp hκm) (intPart y0 hy0 cz0)
    refine eL.trans (HEq.trans ?_ (HG hjm))
    rw [← heq, intPart_interiorLineMap]
    exact (pointMap_two y0 y0' yb' hn0 χ0 j (χ1.comp κ) hsq hχ0m hjm (hχ1m.comp hκm)
      (intPart y0 hy0 cz0)).symm
  · rw [e1]
    exact isCoeffClass_castL (R := R) yb hdeg _ _
      (isCoeffClass_pointMap (R := R) y0 yb _ κ hκm _ _ hcR)

theorem obsIncl_injective {κ1 κ2 : Type} [DecidableEq κ1] [DecidableEq κ2]
    (L : GA.Labels.{0, 0} κ1) (M : GA.Labels.{0, 0} κ2) (r : κ1 → κ2)
    (hr : Function.Injective r) (h : ∀ a, labelAt M (r a) = labelAt L a) (I : Finset κ1) :
    Function.Injective (obsIncl L M r hr h I) := by
  intro v w e
  funext a
  have ea := congrFun e (inclEquiv r hr I a)
  rw [obsIncl_apply, obsIncl_apply] at ea
  exact (epsIncl L M r h a.1).injective ea

theorem face_obs {ι μ ν : Type} [DecidableEq ι] [DecidableEq μ] [DecidableEq ν]
    (L : GA.Labels.{0, 0} ι) (P1 : GA.Labels.{0, 0} ν) (P0 : GA.Labels.{0, 0} μ)
    (inc : ι → ν) (r : ν → μ) (hr : Function.Injective r)
    (hl : ∀ a, labelAt P0 (r a) = labelAt P1 a) (I : Finset ι)
    (φ1 : C(GA.E L I, GA.E P1 (I.image inc)))
    (hφ1c : ∀ v (a : ↥I), HEq (φ1 v ⟨inc a.1, Finset.mem_image_of_mem inc a.2⟩) (v a))
    (φ0 : C(GA.E L I, GA.E P0 ((I.image inc).image r)))
    (hφ0c : ∀ v (a : ↥I) (hm : r (inc a.1) ∈ (I.image inc).image r),
      HEq (φ0 v ⟨_, hm⟩) (v a))
    (hφ1m : Set.MapsTo φ1 {0}ᶜ {0}ᶜ) (hφ0m : Set.MapsTo φ0 {0}ᶜ {0}ᶜ)
    (hd1 : GA.dimE L I = GA.dimE P1 (I.image inc))
    (hd0 : GA.dimE L I = GA.dimE P0 ((I.image inc).image r))
    (wz : GA.ObsLine L I ℤ) :
    ∃ φ10 : C(GA.E P1 (I.image inc), GA.E P0 ((I.image inc).image r)),
      ObsMatches P1 P0 r (I.image inc) φ10 ∧
      PushesTo φ10 0 0 (n := GA.dimE P1 (I.image inc)) (m := GA.dimE P0 ((I.image inc).image r))
        ((obsLineMap φ1 hφ1m hd1).hom wz) ((obsLineMap φ0 hφ0m hd0).hom wz) := by
  refine ⟨obsIncl P1 P0 r hr hl (I.image inc), ?_, ?_⟩
  · refine ⟨obsIncl_injective _ _ _ _ _ _, ?_, fun e a => obsIncl_heq _ _ _ _ _ _ e a _⟩
    funext b
    obtain ⟨a, rfl⟩ := (inclEquiv r hr (I.image inc)).surjective b
    rw [obsIncl_apply]
    exact map_zero _
  · have hcomp : ∀ v, obsIncl P1 P0 r hr hl (I.image inc) (φ1 v) = φ0 v := by
      intro v
      funext b
      obtain ⟨b, hb⟩ := b
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
      apply eq_of_heq
      refine (obsIncl_heq _ _ _ _ _ _ (φ1 v) ⟨inc a, ha'⟩ hb).trans ?_
      exact (hφ1c v ⟨a, ha⟩).trans (hφ0c v ⟨a, ha⟩ hb).symm
    intro hm
    rw [obsLineMap_apply, obsLineMap_apply]
    refine HEq.trans ?_ (castL_heq _ _ _).symm
    exact pointMap_two _ _ _ hd1 φ1 _ φ0 hcomp hφ1m hm hφ0m wz

/-! ### Boundary germ of a face stratum -/

theorem germ_face (c : GeomContext) (t : FlowTriple c.P) (τ0 τ1 : c.F.X.Strata t)
    (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t τ0 τ1)
    (x : c.F.X.obj t) (hx : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ τ0)
    (I' : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t τ1))
    (y0 : (c.Atl.atlas t τ0).atlas.Regular (I'.image (restrIdx c.Atl.index hfi.1)))
    (hy0 : y0.val ∉ (c.Atl.atlas t τ0).atlas.charts.bd (I'.image (restrIdx c.Atl.index hfi.1)))
    (foot0 : GA.Foot (c.Atl.atlas t τ0).atlas.transitions ∅ (I'.image (restrIdx c.Atl.index hfi.1))
      y0.val ((c.Atl.atlas t τ0).atlas.base ⟨x, hx⟩)) :
    ∃ (j : C((c.Atl.atlas t τ0).atlas.Regular (I'.image (restrIdx c.Atl.index hfi.1)),
        GA.BoundaryRegular (c.Atl.atlas t τ1).atlas I'))
      (_ : Function.Injective j)
      (_ : ∀ z, (j z).val.val =
        ((c.Atl.identification.restr t τ0 τ1 hfi.1 I').symm z.val).val)
      (foot1 : GA.Foot (c.Atl.atlas t τ1).atlas.transitions ∅ I' (j y0).val.val
        ((c.Atl.atlas t τ1).atlas.base ⟨x, hx.trans hfi.1⟩)),
      ∀ (φ : C(GA.E (c.Atl.atlas t τ1).atlas.lab I',
          GA.E (c.Atl.atlas t τ0).atlas.lab (I'.image (restrIdx c.Atl.index hfi.1))))
        (_ : ObsMatches (c.Atl.atlas t τ1).atlas.lab (c.Atl.atlas t τ0).atlas.lab
          (restrIdx c.Atl.index hfi.1) I' φ)
        (g : ↥((c.ω.O t τ1).fiber ⟨x, hx.trans hfi.1⟩))
        (w1 : ↥(GA.ObsLine (c.Atl.atlas t τ1).atlas.lab I' ℤ))
        (w0 : ↥(GA.ObsLine (c.Atl.atlas t τ0).atlas.lab
          (I'.image (restrIdx c.Atl.index hfi.1)) ℤ)),
        PushesTo φ 0 0 (n := GA.dimE (c.Atl.atlas t τ1).atlas.lab I')
          (m := GA.dimE (c.Atl.atlas t τ0).atlas.lab (I'.image (restrIdx c.Atl.index hfi.1)))
          w1 w0 →
        PushesTo j y0 (j y0)
          (intPart y0 hy0 (c.ω.isOrientation t τ0 _ ⟨x, hx⟩ y0 foot0
            (c.ω.boundaryIso t τ1 τ0 hfi x hx g) w0))
          (bdPart (j y0).val (j y0).property
            (c.ω.isOrientation t τ1 I' ⟨x, hx.trans hfi.1⟩ (j y0).val foot1 g w1)) := by
  let SA1 := (c.Atl.atlas t τ1)
  let SA0 := (c.Atl.atlas t τ0)
  let K := I'.image (restrIdx c.Atl.index hfi.1)
  let e := c.Atl.identification.restr t τ0 τ1 hfi.1 I'
  have hr := c.Atl.identification.restr_isRestriction t τ0 τ1 hfi.1
  have hlt : τ0 < τ1 := lt_of_le_of_ne hfi.1 (fun h => by
    have := hfi.2.2
    rw [h] at this
    omega)
  have hreg : ∀ z : SA0.atlas.Regular K, (e.symm z.val).val ∈ SA1.atlas.charts.reg I' := by
    intro z
    exact (hr.2.2.2.2.2.1 I' (e.symm z.val)).2
      (show e (e.symm z.val) ∈ SA0.atlas.charts.reg K by
        rw [e.apply_symm_apply]; exact z.property)
  have hbd : ∀ z : SA0.atlas.Regular K, (e.symm z.val).val ∈ SA1.atlas.charts.bd I' := by
    intro z
    rw [← SA1.chart_bd I']
    show SA1.chartLevel I' (e.symm z.val).val ∈ SA1.baseStrata.boundary
    rw [show SA1.baseStrata.boundary = {u | u.val < τ1} by
      simp only [SA1]
      rw [c.Atl.baseStrata_eq t τ1]
      rfl]
    exact lt_of_le_of_lt (show (SA1.chartLevel I' (e.symm z.val).val).val ≤ τ0 from
      (e.symm z.val).property) hlt
  let j : C(SA0.atlas.Regular K, GA.BoundaryRegular SA1.atlas I') :=
    ⟨fun z => ⟨⟨(e.symm z.val).val, hreg z⟩, hbd z⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
        (e.symm.continuous.comp continuous_subtype_val)) _) _⟩
  have jinj : Function.Injective j := by
    intro a b h
    have h1 : (e.symm a.val).val = (e.symm b.val).val :=
      congrArg (fun z : GA.BoundaryRegular SA1.atlas I' => z.val.val) h
    exact Subtype.ext (e.symm.injective (Subtype.ext h1))
  have hxc : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ τ1 := hx.trans hfi.1
  have hclosed : SA1.baseStrata.level ⟨x, hxc⟩ ≤ ⟨τ0, hfi.1⟩ := by
    have h : SA1.baseStrata = (c.F.toFlowCategoryDiagram.stratification t).restrictClosed τ1 :=
      c.Atl.baseStrata_eq t τ1
    rw [h]
    exact hx
  let xc : ↥(VA.closedStratum SA1.baseStrata ⟨τ0, hfi.1⟩) := ⟨⟨x, hxc⟩, hclosed⟩
  have foot1 : GA.Foot SA1.atlas.transitions ∅ I' (j y0).val.val
      (SA1.atlas.base ⟨x, hxc⟩) := by
    have hrel : (⟨x, hx⟩ : CornerSpace c.F.toFlowCategoryDiagram t τ0).1 = xc.1.1 := rfl
    have hbase := hr.2.2.2.2.2.2.2.2.2.2 xc ⟨x, hx⟩ hrel
    have transport : ∀ (K1 : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t τ0))
        (_ : K1 = ∅) (a : SA0.atlas.charts.space K1) (b : SA0.atlas.charts.space ∅),
        HEq a b → GA.Foot SA0.atlas.transitions ∅ K y0.val b →
          GA.Foot SA0.atlas.transitions K1 K y0.val a := by
      intro K1 hK1 a b hab hf
      subst hK1
      rw [eq_of_heq hab]
      exact hf
    have f0 := transport (Finset.image (restrIdx c.Atl.index hfi.1) ∅) (Finset.image_empty _)
      _ _ hbase foot0
    have f1 : GA.Foot (SA1.closedStratumPre ⟨τ0, hfi.1⟩).transitions ∅ I' (e.symm y0.val)
        ((SA1.closedStratumPre ⟨τ0, hfi.1⟩).base xc) := by
      refine (hr.2.2.2.2.2.2.2.1 ∅ I' (e.symm y0.val) _).2 ?_
      erw [e.apply_symm_apply]
      exact f0
    obtain ⟨h, z, hz⟩ := f1
    exact ⟨h, z, congrArg Subtype.val hz⟩
  refine ⟨j, jinj, fun _ => rfl, foot1, fun φ hφ g w1 w0 hpush => ?_⟩
  have hj : ∀ y', (j y').val.val =
      ((c.ω.identification.restr t τ0 τ1 hfi.1 I').symm y'.val).val := by
    intro y'
    rw [c.ω.identification_eq]
    rfl
  have H := c.ω.pinned.boundary_value t τ1 τ0 hfi x hx I' y0 foot0 j jinj hj foot1 φ hφ
    g w1 w0 hpush
  set v1 := c.ω.isOrientation t τ0 _ ⟨x, hx⟩ y0 foot0
    (c.ω.boundaryIso t τ1 τ0 hfi x hx g) w0
  set v2 := c.ω.isOrientation t τ1 I' ⟨x, hxc⟩ (j y0).val foot1 g w1
  obtain ⟨Φ₁, hsec₁, -⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.stalkByRelief _ _ _
    SA0.atlas ℤ K
  obtain ⟨Φ₂, hsec₂, -⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.stalkByRelief _ _ _
    SA1.atlas ℤ I'
  obtain ⟨U₁, hy₁, a₁, ha₁⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.germ_surj
    (GA.regularOrientation SA0.atlas K ℤ) y0 ((Φ₁ y0).inv v1)
  obtain ⟨U₂, hy₂, a₂, ha₂⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.germ_surj
    (GA.regularOrientation SA1.atlas I' ℤ) (j y0).val ((Φ₂ (j y0).val).inv v2)
  have e₁ : (Φ₁ y0).hom (HA.openGerm (GA.regularOrientation SA0.atlas K ℤ) U₁ y0 hy₁ a₁) =
      v1 := by
    rw [ha₁]
    exact (Φ₁ y0).inv_hom_id_apply v1
  have e₂ : (Φ₂ (j y0).val).hom
      (HA.openGerm (GA.regularOrientation SA1.atlas I' ℤ) U₂ (j y0).val hy₂ a₂) = v2 := by
    rw [ha₂]
    exact (Φ₂ (j y0).val).inv_hom_id_apply v2
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ := hsec₁ U₁ a₁ y0 hy₁
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ := hsec₂ U₂ a₂ (j y0).val hy₂
  have r₁ : c₁.Represents y0 (interior_subset hK₁) v1 := by
    have h := hc₁ y0 (interior_subset hK₁)
    rwa [e₁] at h
  have r₂ : c₂.Represents (j y0).val (interior_subset hK₂) v2 := by
    have h := hc₂ (j y0).val (interior_subset hK₂)
    rwa [e₂] at h
  exact (H K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂).self_of_nhds (interior_subset hK₁)
    (interior_subset hK₂) hy0 v1 v2 r₁ r₂

/-! ### Dimension, boundary regularity, and obstruction helpers on `closedA hs1` -/

theorem cornerAtlas_dim (c : GeomContext) (t : FlowTriple c.P) (u s : c.F.X.Strata t)
    (hs : s ≤ u) :
    (c.subB.atlas t u).baseStrata.dim ⟨s, hs⟩ = cornerDim c.F.toFlowCategoryDiagram t s := by
  rw [c.subB.baseStrata_eq t u]
  change (c.F.toFlowCategoryDiagram.stratification t).dim s = _
  exact c.F.toFlowCategoryDiagram.stratification_dim _ _

theorem face_regDim_sub (c : GeomContext) (t : FlowTriple c.P) {s0 s1 u : c.F.X.Strata t}
    (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t s0 s1)
    (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
    (yb : GA.BoundaryRegular (closedA c.data t hs1) I) :
    GA.regDim (closedA c.data t hs0) I = GA.regDim (closedA c.data t hs1) I - 1 := by
  obtain ⟨m, hm, -⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.half_chart
    (closedA c.data t hs1) I yb.val yb.property
  have hcodim : cornerDim c.F.toFlowCategoryDiagram t s0 =
      cornerDim c.F.toFlowCategoryDiagram t s1 - 1 := by
    have := hfi.2.2
    unfold cornerDim
    push_cast [this]
    ring
  have h0 : GA.regDim (closedA c.data t hs0) I =
      (cornerDim c.F.toFlowCategoryDiagram t s0 +
        (GA.dimE (c.subB.atlas t u).atlas.lab I : ℤ)).toNat :=
    congrArg (fun d : ℤ => (d + (GA.dimE (c.subB.atlas t u).atlas.lab I : ℤ)).toNat)
      (cornerAtlas_dim c t u s0 hs0)
  have h1 : GA.regDim (closedA c.data t hs1) I =
      (cornerDim c.F.toFlowCategoryDiagram t s1 +
        (GA.dimE (c.subB.atlas t u).atlas.lab I : ℤ)).toNat :=
    congrArg (fun d : ℤ => (d + (GA.dimE (c.subB.atlas t u).atlas.lab I : ℤ)).toNat)
      (cornerAtlas_dim c t u s1 hs1)
  omega

theorem cornerRefIdx_injective (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t}
    (hsu : s ≤ u) : Function.Injective (cornerRefIdx c t hsu) := by
  intro a b hab
  exact (c.data.ident.restr_isRestriction t s u hsu).1 ((c.restriction t s).1 hab)

theorem cornerRefIdx_labelAt (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t}
    (hsu : s ≤ u) (a : cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u) :
    labelAt (c.Atl.atlas t s).atlas.lab (cornerRefIdx c t hsu a) =
      labelAt (closedA c.data t hsu).lab a :=
  ((c.restriction t s).2.1 (restrIdx c.subB.index hsu a)).trans
    ((c.data.ident.restr_isRestriction t s u hsu).2.1 a)

theorem dimE_cornerRefIdx (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t}
    (hsu : s ≤ u) (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u)) :
    GA.dimE (closedA c.data t hsu).lab I =
      GA.dimE (c.Atl.atlas t s).atlas.lab (I.image (cornerRefIdx c t hsu)) := by
  unfold GA.dimE
  rw [Finset.sum_image (fun a _ b _ h => cornerRefIdx_injective c t hsu h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hl := cornerRefIdx_labelAt c t hsu a
  have aux : ∀ (l1 l2 : IndexLabel), l1 = l2 →
      @Module.finrank ℝ l2.E _ l2.normed.toAddCommMonoid l2.normedSpace.toModule =
        @Module.finrank ℝ l1.E _ l1.normed.toAddCommMonoid l1.normedSpace.toModule := by
    rintro l1 _ rfl; rfl
  exact aux _ _ hl

theorem regDim_cornerRefIdx (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t}
    (hsu : s ≤ u) (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u)) :
    GA.regDim (closedA c.data t hsu) I =
      GA.regDim (c.Atl.atlas t s).atlas (I.image (cornerRefIdx c t hsu)) := by
  unfold GA.regDim
  exact congrArg Int.toNat (congrArg₂ (· + ·) (cornerAtlas_dim c t u s hsu)
    (congrArg Int.ofNat (dimE_cornerRefIdx c t hsu I)))

theorem image_cornerRefIdx_restr (c : GeomContext) (t : FlowTriple c.P)
    {s0 s1 u : c.F.X.Strata t} (hle : s0 ≤ s1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u)) :
    I.image (cornerRefIdx c t hs0) =
      (I.image (cornerRefIdx c t hs1)).image (restrIdx c.Atl.index hle) := by
  ext b
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨cornerRefIdx c t hs1 a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem image_cornerRefIdx_inc (c : GeomContext) (t : FlowTriple c.P)
    {s u : c.F.X.Strata t} (hsu : s ≤ u)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u)) :
    I.image (cornerRefIdx c t hsu) =
      (I.image (Resolution.incIdx c.e t u)).image (restrIdx c.Atl.index hsu) := by
  ext b
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Resolution.incIdx c.e t u a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

private theorem heq_of_spaceCast {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) (y : C.space I) : HEq (spaceCast C e y) y := by
  subst e; exact HEq.rfl

private theorem spaceCast_bd_iff {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) (y : C.space I) :
    spaceCast C e y ∈ C.bd J ↔ y ∈ C.bd I := by
  subst e; rfl

/-- From `IsCornerRefMap c t hs1 mu1`, `mu1 I` maps `BoundaryRegular (closedA hs1) I`
injectively and continuously into `BoundaryRegular (c.Atl.atlas t s1).atlas (I.image (cornerRefIdx hs1))`. -/
theorem exists_chi1_of_cornerRefMap (c : GeomContext) (t : FlowTriple c.P)
    {s1 u : c.F.X.Strata t} (hs1 : s1 ≤ u)
    (mu1 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t hs1).charts.space I,
        (c.Atl.atlas t s1).atlas.charts.space (I.image (cornerRefIdx c t hs1))))
    (hmu1 : IsCornerRefMap c t hs1 mu1)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u)) :
    ∃ χ1 : C(GA.BoundaryRegular (closedA c.data t hs1) I,
        GA.BoundaryRegular (c.Atl.atlas t s1).atlas (I.image (cornerRefIdx c t hs1))),
      (∀ z, (χ1 z).val.val = mu1 I z.val.val) ∧ Function.Injective χ1 := by
  have eI : (I.image (restrIdx c.subB.index hs1)).image (Resolution.incIdx c.e t s1) =
      I.image (cornerRefIdx c t hs1) := by
    ext b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨restrIdx c.subB.index hs1 a, ⟨a, ha, rfl⟩, rfl⟩
  have hmu1_eq : ∀ y : (closedA c.data t hs1).charts.space I,
      mu1 I y = spaceCast (c.Atl.atlas t s1).atlas.charts eI
        (c.hc t s1 (I.image (restrIdx c.subB.index hs1))
          (c.data.ident.restr t s1 u hs1 I ⟨y.val, y.property⟩)) := by
    intro y
    have hl : (c.Atl.atlas t u).chartLevel (I.image (Resolution.incIdx c.e t u))
        (c.hc t u I y.val) ≤ ⟨s1, hs1⟩ := by
      change ((c.Atl.atlas t u).chartLevel _ (c.hc t u I y.val)).1 ≤ s1
      rw [← c.level t u I y.val]
      exact y.property
    have h1 := hmu1 I y hl
    have h2 := c.hc_restr t s1 u hs1 I y.val y.property hl
    have h3 := heq_of_spaceCast (c.Atl.atlas t s1).atlas.charts eI
      (c.hc t s1 (I.image (restrIdx c.subB.index hs1))
        (c.data.ident.restr t s1 u hs1 I ⟨y.val, y.property⟩))
    exact eq_of_heq (h1.trans (h2.symm.trans h3.symm))
  have hreg : ∀ z : GA.BoundaryRegular (closedA c.data t hs1) I,
      mu1 I z.val.val ∈ (c.Atl.atlas t s1).atlas.charts.reg (I.image (cornerRefIdx c t hs1)) := by
    intro z
    rw [hmu1_eq z.val.val, spaceCast_reg]
    have hr1 := (c.data.ident.restr_isRestriction t s1 u hs1).2.2.2.2.2.1 I z.val.val
    have hr2 := (c.restriction t s1).2.2.2.2.2.1 (I.image (restrIdx c.subB.index hs1))
      (c.data.ident.restr t s1 u hs1 I z.val.val)
    exact hr2.1 (hr1.1 z.val.property)
  have hbd : ∀ z : GA.BoundaryRegular (closedA c.data t hs1) I,
      mu1 I z.val.val ∈ (c.Atl.atlas t s1).atlas.charts.bd (I.image (cornerRefIdx c t hs1)) := by
    intro z
    rw [hmu1_eq z.val.val, spaceCast_bd_iff]
    have hb2 := (c.restriction t s1).2.2.2.2.2.2.1 (I.image (restrIdx c.subB.index hs1))
      (c.data.ident.restr t s1 u hs1 I z.val.val)
    apply hb2.1
    change c.data.ident.restr t s1 u hs1 I z.val.val ∈ (c.subB.atlas t s1).atlas.charts.bd _
    rw [← (c.subB.atlas t s1).chart_bd]
    show (c.subB.atlas t s1).chartLevel _ (c.data.ident.restr t s1 u hs1 I z.val.val) ∈
      (c.subB.atlas t s1).baseStrata.boundary
    rw [show (c.subB.atlas t s1).baseStrata.boundary = {v | v.1 < s1} by
      rw [c.subB.baseStrata_eq t s1]; rfl]
    show ((c.subB.atlas t s1).chartLevel _ (c.data.ident.restr t s1 u hs1 I z.val.val)).1 < s1
    rw [c.data.ident.restr_level t s1 u hs1 I z.val.val]
    exact z.property
  let χ1 : C(GA.BoundaryRegular (closedA c.data t hs1) I,
      GA.BoundaryRegular (c.Atl.atlas t s1).atlas (I.image (cornerRefIdx c t hs1))) :=
    ⟨fun z => ⟨⟨mu1 I z.val.val, hreg z⟩, hbd z⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        ((mu1 I).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) _) _⟩
  refine ⟨χ1, fun _ => rfl, ?_⟩
  intro a b hab
  have e1 : mu1 I a.val.val = mu1 I b.val.val :=
    congrArg (fun q : GA.BoundaryRegular (c.Atl.atlas t s1).atlas
      (I.image (cornerRefIdx c t hs1)) => q.val.val) hab
  rw [hmu1_eq a.val.val, hmu1_eq b.val.val] at e1
  have e2 : c.hc t s1 _ (c.data.ident.restr t s1 u hs1 I a.val.val) =
      c.hc t s1 _ (c.data.ident.restr t s1 u hs1 I b.val.val) := by
    have := (heq_of_spaceCast (c.Atl.atlas t s1).atlas.charts eI _).symm.trans
      ((heq_of_eq e1).trans (heq_of_spaceCast (c.Atl.atlas t s1).atlas.charts eI _))
    exact eq_of_heq this
  have e3 : a.val.val = b.val.val :=
    (c.data.ident.restr t s1 u hs1 I).injective ((c.hc t s1 _).injective e2)
  exact Subtype.ext (Subtype.ext e3)

/-! ### Main comparison: `RefValue` on `s0` implies `RefBdValue` on `s1` -/

theorem refValue_to_refBdValue (c : GeomContext) (t : FlowTriple c.P)
    {s0 s1 u : c.F.X.Strata t} (hlt : s0 < s1)
    (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t s0 s1)
    (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (mu0 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t hs0).charts.space I,
        (c.Atl.atlas t s0).atlas.charts.space (I.image (cornerRefIdx c t hs0))))
    (hmu0 : IsCornerRefMap c t hs0 mu0)
    (mu1 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t hs1).charts.space I,
        (c.Atl.atlas t s1).atlas.charts.space (I.image (cornerRefIdx c t hs1))))
    (hmu1 : IsCornerRefMap c t hs1 mu1)
    (x : c.F.X.obj t) (hx : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ s0)
    (r1 : c.R) (σ : c.R) (hσ : σ * σ = 1)
    (g1 : ↥((c.ω.O t s1).fiber ⟨x, hx.trans hlt.le⟩))
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
    (y0 : (closedA c.data t hs0).Regular I)
    (hy0 : y0.val ∉ (closedA c.data t hs0).charts.bd I)
    (w : GA.ObsLine (closedA c.data t hs0).lab I c.R)
    (cc : GA.interiorLine (closedA c.data t hs0) I y0 c.R)
    (hRef : RefValue (closedA c.data t hs0) c.R (c.Atl.atlas t s0).atlas (c.ω.O t s0)
      (c.ω.isOrientation t s0) (cornerRefIdx c t hs0) mu0 ⟨x, hx⟩
      ((σ * r1) ⊗ₜ[ℤ] c.ω.boundaryIso t s1 s0 hfi x hx g1) I y0 hy0 w cc) :
    ∃ (hdeg : GA.regDim (closedA c.data t hs0) I = GA.regDim (closedA c.data t hs1) I - 1)
      (cR0 : HA.pointH c.R y0 (GA.regDim (closedA c.data t hs0) I)) (ρ : c.R),
      cc = ρ • cR0 ∧
      RefBdValue (closedA c.data t hs1) c.R (c.Atl.atlas t s1).atlas (c.ω.O t s1)
        (c.ω.isOrientation t s1) (cornerRefIdx c t hs1) mu1 ⟨x, hx.trans hlt.le⟩
        (r1 ⊗ₜ[ℤ] g1) I
        (kappaReg (c.subB.atlas t u) (c.data.valid t u)
          (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt I y0) w
        (castL (R := c.R)
          (kappaReg (c.subB.atlas t u) (c.data.valid t u)
            (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt I y0) hdeg
          (σ • ρ • HA.pointMap c.R y0
            (kappaReg (c.subB.atlas t u) (c.data.valid t u)
              (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt I y0)
            (GA.regDim (closedA c.data t hs0) I)
            (kappaReg (c.subB.atlas t u) (c.data.valid t u)
              (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt I)
            (kappaReg_mapsTo (c.subB.atlas t u) (c.data.valid t u)
              (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt I y0) cR0)) := by
  obtain ⟨g0, r, hsr, y0', hy0'_val, foot0, hy0', φ0, hφ0c, hφ0m, hd0, χ0, hχ0v, hχ0m, hn0,
    wz0, cz0, cR0, heq, hw, hcR, hcc⟩ := hRef
  let hlt' : (⟨s0, hs0⟩ : CornerStrata c.F.toFlowCategoryDiagram t u) < ⟨s1, hs1⟩ := hlt
  let yb := kappaReg (c.subB.atlas t u) (c.data.valid t u) (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt' I y0
  have hdeg := face_regDim_sub c t hfi hs1 hs0 I yb
  refine ⟨hdeg, cR0, r, hcc, ?_⟩
  -- Pull `g0` back along `boundaryIso` and derive `r1 ⊗ₜ g1 = (σ * r) ⊗ₜ g1'`
  let g1' : ↥((c.ω.O t s1).fiber ⟨x, hx.trans hlt.le⟩) :=
    (c.ω.boundaryIso t s1 s0 hfi x hx).symm g0
  have hg1' : c.ω.boundaryIso t s1 s0 hfi x hx g1' = g0 :=
    (c.ω.boundaryIso t s1 s0 hfi x hx).apply_symm_apply g0
  have hsr1 : (r1 ⊗ₜ[ℤ] g1 : c.R ⊗[ℤ] ↥((c.ω.O t s1).fiber ⟨x, hx.trans hlt.le⟩)) =
      (σ * r) ⊗ₜ[ℤ] g1' := by
    have hmap := congrArg (LinearMap.lTensor c.R (c.ω.boundaryIso t s1 s0 hfi x hx).symm.toLinearMap) hsr
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hmap
    have hsm := congrArg (fun z => σ • z) hmap
    simp only [TensorProduct.smul_tmul', smul_eq_mul, ← mul_assoc, hσ, one_mul] at hsm
    exact hsm
  -- Build `χ1`, `φ1`, `hn1` on `closedA hs1`
  obtain ⟨χ1, hχ1v, hχ1inj⟩ := exists_chi1_of_cornerRefMap c t hs1 mu1 hmu1 I
  have hn1 : GA.regDim (closedA c.data t hs1) I =
      GA.regDim (c.Atl.atlas t s1).atlas (I.image (cornerRefIdx c t hs1)) :=
    regDim_cornerRefIdx c t hs1 I
  let φ1 : C(GA.E (closedA c.data t hs1).lab I,
      GA.E (c.Atl.atlas t s1).atlas.lab (I.image (cornerRefIdx c t hs1))) :=
    obsIncl (closedA c.data t hs1).lab (c.Atl.atlas t s1).atlas.lab (cornerRefIdx c t hs1)
      (cornerRefIdx_injective c t hs1) (cornerRefIdx_labelAt c t hs1) I
  have hφ1c : ∀ v (a : ↥I),
      HEq (φ1 v ⟨cornerRefIdx c t hs1 a.1, Finset.mem_image_of_mem _ a.2⟩) (v a) :=
    fun v a => obsIncl_heq _ _ _ _ _ _ v a _
  have hφ1m : Set.MapsTo φ1 {0}ᶜ {0}ᶜ := by
    intro v hv h0
    apply hv
    apply obsIncl_injective _ _ _ (cornerRefIdx_injective c t hs1)
      (cornerRefIdx_labelAt c t hs1) I
    refine h0.trans ?_
    funext b
    obtain ⟨a, rfl⟩ := (inclEquiv (cornerRefIdx c t hs1)
      (cornerRefIdx_injective c t hs1) I).surjective b
    rw [obsIncl_apply]
    exact (map_zero _).symm
  have hd1 : GA.dimE (closedA c.data t hs1).lab I =
      GA.dimE (c.Atl.atlas t s1).atlas.lab (I.image (cornerRefIdx c t hs1)) :=
    dimE_cornerRefIdx c t hs1 I
  -- Abstract `K = I.image (cornerRefIdx hs0)` so we can `subst` with `(I.image (cornerRefIdx hs1)).image (restrIdx hfi.1)`
  have hK_eq : I.image (cornerRefIdx c t hs0) =
      (I.image (cornerRefIdx c t hs1)).image (restrIdx c.Atl.index hfi.1) :=
    image_cornerRefIdx_restr c t hfi.1 hs1 hs0 I
  have hchi_eq : χ0 y0 = y0' := Subtype.ext ((hχ0v y0).trans hy0'_val.symm)
  -- Helper parameterized by `K` so `subst hK` identifies `K` definitionally
  have main_aux : ∀ (K : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s0))
      (hK : K = (I.image (cornerRefIdx c t hs1)).image (restrIdx c.Atl.index hfi.1))
      (mu0' : C((closedA c.data t hs0).charts.space I, (c.Atl.atlas t s0).atlas.charts.space K))
      (hmu0' : ∀ (y : (closedA c.data t hs0).charts.space I)
        (hl : (c.Atl.atlas t u).chartLevel (I.image (Resolution.incIdx c.e t u))
          (c.hc t u I y.val) ≤ ⟨s0, hs0⟩),
        HEq (mu0' y) (c.Atl.identification.restr t s0 u hs0
          (I.image (Resolution.incIdx c.e t u)) ⟨c.hc t u I y.val, hl⟩))
      (y0'' : (c.Atl.atlas t s0).atlas.Regular K)
      (hy0''_val : y0''.val = mu0' y0.val)
      (foot0' : GA.Foot (c.Atl.atlas t s0).atlas.transitions ∅ K y0''.val
        ((c.Atl.atlas t s0).atlas.base ⟨x, hx⟩))
      (hy0'' : y0''.val ∉ (c.Atl.atlas t s0).atlas.charts.bd K)
      (φ0' : C(GA.E (closedA c.data t hs0).lab I, GA.E (c.Atl.atlas t s0).atlas.lab K))
      (hφ0c' : ∀ v (a : ↥I) (hm : restrIdx c.Atl.index hfi.1 (cornerRefIdx c t hs1 a.1) ∈ K),
        HEq (φ0' v ⟨_, hm⟩) (v a))
      (hφ0m' : Set.MapsTo φ0' {0}ᶜ {0}ᶜ)
      (hd0' : GA.dimE (closedA c.data t hs0).lab I = GA.dimE (c.Atl.atlas t s0).atlas.lab K)
      (χ0' : C((closedA c.data t hs0).Regular I, (c.Atl.atlas t s0).atlas.Regular K))
      (hχ0v' : ∀ z, (χ0' z).val = mu0' z.val)
      (hχ0m' : Set.MapsTo χ0' {y0}ᶜ {y0''}ᶜ)
      (hn0' : GA.regDim (closedA c.data t hs0) I = GA.regDim (c.Atl.atlas t s0).atlas K)
      (heq' : (interiorLineMap _ _ χ0' hχ0m' hy0 hy0'' hn0').hom cz0 =
        c.ω.isOrientation t s0 K ⟨x, hx⟩ y0'' foot0' g0 ((obsLineMap φ0' hφ0m' hd0').hom wz0)),
      RefBdValue (closedA c.data t hs1) c.R (c.Atl.atlas t s1).atlas (c.ω.O t s1)
        (c.ω.isOrientation t s1) (cornerRefIdx c t hs1) mu1 ⟨x, hx.trans hlt.le⟩
        (r1 ⊗ₜ[ℤ] g1) I yb w
        (castL (R := c.R) yb hdeg
          (σ • r • HA.pointMap c.R y0 yb (GA.regDim (closedA c.data t hs0) I)
            (kappaReg (c.subB.atlas t u) (c.data.valid t u) hlt' I)
            (kappaReg_mapsTo (c.subB.atlas t u) (c.data.valid t u) hlt' I y0) cR0)) := by
    intro K hK mu0' hmu0' y0'' hy0''_val foot0' hy0'' φ0' hφ0c' hφ0m' hd0' χ0' hχ0v' hχ0m' hn0' heq'
    subst hK
    obtain ⟨j, hjinj, hj, foot1, H⟩ := germ_face c t s0 s1 hfi x hx
      (I.image (cornerRefIdx c t hs1)) y0'' hy0'' foot0'
    -- Commutativity `j (χ0' z) = χ1 (kappaReg z)` from `restr_trans` and `IsCornerRefMap`
    have hsq : ∀ z, j (χ0' z) = χ1 (kappaReg (c.subB.atlas t u) (c.data.valid t u) hlt' I z) := by
      intro z
      refine Subtype.ext (Subtype.ext ?_)
      rw [hj, hχ1v]
      have hl0 : (c.Atl.atlas t u).chartLevel (I.image (Resolution.incIdx c.e t u))
          (c.hc t u I z.val.val) ≤ ⟨s0, hs0⟩ := by
        change ((c.Atl.atlas t u).chartLevel _ (c.hc t u I z.val.val)).1 ≤ s0
        rw [← c.level t u I z.val.val]
        exact z.val.property
      have hl1 : (c.Atl.atlas t u).chartLevel (I.image (Resolution.incIdx c.e t u))
          (c.hc t u I z.val.val) ≤ ⟨s1, hs1⟩ :=
        le_trans hl0 hfi.1
      have hlev_r1 : (c.Atl.atlas t s1).chartLevel
          ((I.image (Resolution.incIdx c.e t u)).image (restrIdx c.Atl.index hs1))
          (c.Atl.identification.restr t s1 u hs1 (I.image (Resolution.incIdx c.e t u))
            ⟨c.hc t u I z.val.val, hl1⟩) ≤ ⟨s0, hfi.1⟩ := by
        change ((c.Atl.atlas t s1).chartLevel _ _).1 ≤ s0
        rw [c.Atl.identification.restr_level t s1 u hs1]
        exact hl0
      have htrans := c.Atl.identification.restr_trans t s0 s1 u hfi.1 hs1
        (I.image (Resolution.incIdx c.e t u)) (c.hc t u I z.val.val) hl0 hl1 hlev_r1
      have h0 := hmu0' z.val hl0
      have h1 := hmu1 I (kappaReg (c.subB.atlas t u) (c.data.valid t u) hlt' I z).val.val hl1
      -- Show `mu1 I (kappaReg z).val.val` has level ≤ s0 in `c.Atl.atlas t s1`
      have eI1 := image_cornerRefIdx_inc c t hs1 I
      have hmu1_cast : ∀ (J1 J2 : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s1))
          (eJ : J1 = J2)
          (a : (c.Atl.atlas t s1).atlas.charts.space J1)
          (b : (c.Atl.atlas t s1).atlas.charts.space J2)
          (hab : HEq a b)
          (hb : (c.Atl.atlas t s1).chartLevel J2 b ≤ ⟨s0, hfi.1⟩)
          (w0 : (c.Atl.atlas t s0).atlas.charts.space (J1.image (restrIdx c.Atl.index hfi.1)))
          (hw0 : HEq w0 (c.Atl.identification.restr t s0 s1 hfi.1 J2 ⟨b, hb⟩)),
          ((c.Atl.identification.restr t s0 s1 hfi.1 J1).symm w0).val = a := by
        intro J1 J2 eJ a b hab hb w0 hw0
        subst eJ
        have hab' : a = b := eq_of_heq hab
        subst hab'
        have hw0' : w0 = c.Atl.identification.restr t s0 s1 hfi.1 J1 ⟨a, hb⟩ := eq_of_heq hw0
        rw [hw0', Homeomorph.symm_apply_apply]
      exact hmu1_cast (I.image (cornerRefIdx c t hs1))
        ((I.image (Resolution.incIdx c.e t u)).image (restrIdx c.Atl.index hs1)) eI1
        (mu1 I (kappaReg (c.subB.atlas t u) (c.data.valid t u) hlt' I z).val.val)
        (c.Atl.identification.restr t s1 u hs1 (I.image (Resolution.incIdx c.e t u))
          ⟨c.hc t u I z.val.val, hl1⟩)
        h1 hlev_r1 (χ0' z).val ((heq_of_eq (hχ0v' z)).trans (h0.trans htrans))
    have hy_chi : χ0' y0 = y0'' := Subtype.ext ((hχ0v' y0).trans hy0''_val.symm)
    have hχ1m : Set.MapsTo χ1 {yb}ᶜ {j y0''}ᶜ := fun z hz e =>
      hz (hχ1inj (e.trans (by rw [← hy_chi, hsq y0])))
    have hjm : Set.MapsTo j {y0''}ᶜ {j y0''}ᶜ := fun z hz e => hz (hjinj e)
    have hr := c.Atl.identification.restr_isRestriction t s0 s1 hfi.1
    obtain ⟨φ10, hobs, hpush⟩ := face_obs (closedA c.data t hs0).lab
      (c.Atl.atlas t s1).atlas.lab (c.Atl.atlas t s0).atlas.lab (cornerRefIdx c t hs1)
      (restrIdx c.Atl.index hfi.1) hr.1 hr.2.1 I φ1 hφ1c φ0' hφ0c' hφ1m hφ0m' hd1 hd0' wz0
    have HG := H φ10 hobs g1' ((obsLineMap φ1 hφ1m hd1).hom wz0)
      ((obsLineMap φ0' hφ0m' hd0').hom wz0) hpush
    rw [hg1', ← heq'] at HG
    obtain ⟨cz1, hz1, hz2⟩ := face_line (closedA c.data t hs0) (closedA c.data t hs1)
      (c.Atl.atlas t s0).atlas (c.Atl.atlas t s1).atlas I
      ((I.image (cornerRefIdx c t hs1)).image (restrIdx c.Atl.index hfi.1))
      (I.image (cornerRefIdx c t hs1)) y0 yb y0'' (j y0'') hy0 hy0''
      (kappaReg (c.subB.atlas t u) (c.data.valid t u) hlt' I) χ0' χ1 j hsq
      (kappaReg_mapsTo (c.subB.atlas t u) (c.data.valid t u) hlt' I y0) hχ0m' hχ1m hjm
      hdeg hn0' hn1 cz0 _
      (c.ω.isOrientation t s1 (I.image (cornerRefIdx c t hs1)) ⟨x, hx.trans hlt.le⟩
        (j y0'').val foot1 g1' ((obsLineMap φ1 hφ1m hd1).hom wz0)) rfl HG c.R cR0 hcR
    have hbase : (j y0'').val.val = mu1 I yb.val.val := by
      rw [← hy_chi, hsq y0, hχ1v]
    have hcast_smul :
        castL (R := c.R) yb hdeg
          (σ • r • HA.pointMap c.R y0 yb (GA.regDim (closedA c.data t hs0) I)
            (kappaReg (c.subB.atlas t u) (c.data.valid t u) hlt' I)
            (kappaReg_mapsTo (c.subB.atlas t u) (c.data.valid t u) hlt' I y0) cR0) =
        (σ * r) • castL (R := c.R) yb hdeg
          (HA.pointMap c.R y0 yb (GA.regDim (closedA c.data t hs0) I)
            (kappaReg (c.subB.atlas t u) (c.data.valid t u) hlt' I)
            (kappaReg_mapsTo (c.subB.atlas t u) (c.data.valid t u) hlt' I y0) cR0) := by
      have aux : ∀ {W : Type} [TopologicalSpace W] (p : W) {n m : ℕ} (h : n = m)
          (a b : c.R) (z : HA.pointH c.R p n),
          castL (R := c.R) p h (a • b • z) = (a * b) • castL (R := c.R) p h z := by
        intro W _ p n m h a b z
        subst h
        simp [castL, mul_smul]
      exact aux yb hdeg σ r _
    exact ⟨g1', σ * r, hsr1, (j y0'').val, hbase, foot1, (j y0'').property,
      φ1, hφ1c, hφ1m, hd1, χ1, hχ1v, hχ1m, hn1, wz0, cz1, _, hz1, hw, hz2, hcast_smul⟩
  exact main_aux (I.image (cornerRefIdx c t hs0)) hK_eq (mu0 I) (hmu0 I) y0' hy0'_val foot0 hy0'
    φ0 (fun v a _ => hφ0c v a) hφ0m hd0 χ0 hχ0v hχ0m hn0 heq

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal

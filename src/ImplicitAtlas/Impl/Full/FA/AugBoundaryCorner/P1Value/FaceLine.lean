import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Transfer

/-!
Generic (abstract atlas) statements used to compare the value of a face section with the
boundary value of the section of the upper stratum.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction
open scoped Classical

set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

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

/-- The push forward of obstruction line classes through a face of the index sets. -/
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

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

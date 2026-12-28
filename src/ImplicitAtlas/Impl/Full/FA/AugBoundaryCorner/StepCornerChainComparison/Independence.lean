import ImplicitAtlas.Specs.Full.FA.AugCornerStepChainComparisonParts
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Gluing
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic
import ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.LeftGrow

/-!
# Independence of the evaluated boundary class from the slice representative

Proves `EvaluatedBoundaryIndependence` (Pardon, Lemma 4.3.2): if two cycles in
`boundarySlicePair A R I y` represent the same local cone class `W` at `pointK x`
through `boundarySliceChainMap` and `HA.vertexIncl`, they define the same homology class
in `boundarySlicePair A R I y`.

Crucially, this proof does not assume `GA.LocallyOrientable A`. It passes via `HA.coneProj`
and `BoundaryId.bdIso` to the relative virtual cochains of the boundary atlas `dA A`,
applies `HA.PureGluingProof.stalk_inj` using `PartialPurity.purity`, `Off.stalk_vanish`,
`Off.twisted_bij`, and `AugQiso.leftGrow_quasiIso`, then pulls back along the slice
quasi-isomorphism (`SliceQuasiIso.slice_pair_isoK` + `quasiIso_fixedMap`) and pushes
forward to `boundarySlicePair A R I y`.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct Classical
noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerChainComparison.Independence

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
open ImplicitAtlas.Full.HA.PureGluingProof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1000000

section Helpers

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R]

private theorem hom_eq_apply {M N : ModuleCat.{0} R} {f g : M ⟶ N} (h : f = g) (x : M) :
    f.hom x = g.hom x :=
  congrArg (fun φ => φ.hom x) h

omit [Fintype ι] in
private theorem bdK_pointK (x : X) (hx : x ∈ A.boundary) :
    bdK A (pointK x) = ⟨{(⟨x, hx⟩ : ↥A.boundary)}, isCompact_singleton⟩ := by
  refine Subtype.ext (Set.ext fun q => ?_)
  simp [bdK, pointK, Subtype.ext_iff]

/-- Right-shrink transfer `(I, J) → (I, I)` is bijective on `H⁰` over a non-boundary point
in `V_I ∩ V_J` (without assuming `GA.LocallyOrientable`). -/
private theorem rightShrink_bij (hU : GA.UnitsAt A.lab R) (I J : Finset ι) (hIJ : I ⊆ J)
    (x : X) (hxI : x ∈ A.regularImage I) (hxJ : x ∈ A.regularImage J) (hb : x ∉ A.boundary) :
    Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
        ⟨{x}, isCompact_singleton⟩) 0).hom := by
  have hm0 : 0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) := by
    obtain ⟨y, hy, _⟩ := hxI
    have h1 := (A.regular_dimension I y hy).1
    have h2 : GA.dimE A.lab I ≤ GA.dimE A.lab Finset.univ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  have htw := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.twisted_bij (R := R)
    A I J hU hIJ x hxI hxJ hb n hn
  have hq : d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ) = 0 := by omega
  have h1 : QuasiIsoAt (VA.twistedTransfer A R I J (Finset.Subset.refl I)
      (Finset.Subset.refl I) hIJ ⟨{x}, isCompact_singleton⟩) n :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).2
      ((ConcreteCategory.isIso_iff_bijective _).2 htw)
  have h2 : QuasiIsoAt (HomologicalComplex.extendMap (VA.twistedTransfer A R I J
      (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ ⟨{x}, isCompact_singleton⟩)
      (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ)))) 0 :=
    (HomologicalComplex.quasiIsoAt_extendMap_iff _
      (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) hq).2 h1
  rw [quasiIsoAt_iff_isIso_homologyMap] at h2
  exact (ConcreteCategory.isIso_iff_bijective _).1 h2

/-- General interval transfer `(a, b) → (c, d)` is bijective on `H⁰` at a non-boundary point
in `V_a ∩ V_b ∩ V_c ∩ V_d`. -/
private theorem relTransfer_bij (hU : GA.UnitsAt A.lab R) {a b c e : Finset ι}
    (hab : a ⊆ b) (hce : c ⊆ e) (l : a ⊆ c) (r : e ⊆ b)
    (x : X) (ha : x ∈ A.regularImage a) (hb : x ∈ A.regularImage b)
    (hc : x ∈ A.regularImage c) (he : x ∈ A.regularImage e) (hnb : x ∉ A.boundary) :
    Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R a b l hce r).app ⟨{x}, isCompact_singleton⟩) 0).hom := by
  let K : KSet X := ⟨{x}, isCompact_singleton⟩
  have hcb : c ⊆ b := hce.trans r
  -- Step 1: (a, b) → (c, b) via 2-out-of-3 with (c, b) → (b, b) and (a, b) → (b, b).
  have h_ab_bb : Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R a b hab (Finset.Subset.refl b) (Finset.Subset.refl b)).app K) 0).hom :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.leftGrow_quasiIso A R hU a b hab x ha hb 0
  have h_cb_bb : Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R c b hcb (Finset.Subset.refl b) (Finset.Subset.refl b)).app K) 0).hom :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.leftGrow_quasiIso A R hU c b hcb x hc hb 0
  have hcomp1 : (VA.relTransfer A R a b l hcb (Finset.Subset.refl b)).app K ≫
        (VA.relTransfer A R c b hcb (Finset.Subset.refl b) (Finset.Subset.refl b)).app K =
      (VA.relTransfer A R a b hab (Finset.Subset.refl b) (Finset.Subset.refl b)).app K :=
    congrArg (fun f => f.app K)
      (VA.relTransfer_comp A R a b l hcb (Finset.Subset.refl b) hcb (Finset.Subset.refl b)
        (Finset.Subset.refl b))
  have h_ab_cb : Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R a b l hcb (Finset.Subset.refl b)).app K) 0).hom := by
    have h := h_ab_bb
    rw [← hcomp1, HomologicalComplex.homologyMap_comp] at h
    exact (Function.Bijective.of_comp_iff' h_cb_bb _).mp h
  -- Step 2: (c, b) → (c, e) via 2-out-of-3 with (c, e) → (c, c) and (c, b) → (c, c).
  have h_cb_cc : Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R c b (Finset.Subset.refl c) (Finset.Subset.refl c) hcb).app K) 0).hom :=
    rightShrink_bij A R hU c b hcb x hc hb hnb
  have h_ce_cc : Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R c e (Finset.Subset.refl c) (Finset.Subset.refl c) hce).app K) 0).hom :=
    rightShrink_bij A R hU c e hce x hc he hnb
  have hcomp2 : (VA.relTransfer A R c b (Finset.Subset.refl c) hce r).app K ≫
        (VA.relTransfer A R c e (Finset.Subset.refl c) (Finset.Subset.refl c) hce).app K =
      (VA.relTransfer A R c b (Finset.Subset.refl c) (Finset.Subset.refl c) hcb).app K :=
    congrArg (fun f => f.app K)
      (VA.relTransfer_comp A R c b (Finset.Subset.refl c) hce r (Finset.Subset.refl c)
        (Finset.Subset.refl c) hce)
  have h_cb_ce : Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R c b (Finset.Subset.refl c) hce r).app K) 0).hom := by
    have h := h_cb_cc
    rw [← hcomp2, HomologicalComplex.homologyMap_comp] at h
    exact (Function.Bijective.of_comp_iff' h_ce_cc _).mp h
  -- Step 3: Compose (a, b) → (c, b) → (c, e).
  have hcomp3 : (VA.relTransfer A R a b l hcb (Finset.Subset.refl b)).app K ≫
        (VA.relTransfer A R c b (Finset.Subset.refl c) hce r).app K =
      (VA.relTransfer A R a b l hce r).app K :=
    congrArg (fun f => f.app K)
      (VA.relTransfer_comp A R a b l hcb (Finset.Subset.refl b) (Finset.Subset.refl c) hce r)
  rw [← hcomp3, HomologicalComplex.homologyMap_comp]
  exact h_cb_ce.comp h_ab_cb

/-- Weighted diagram map of `relDiagram` at a non-boundary point is bijective on `H⁰`. -/
private theorem relDiagram_map_bij (hU : GA.UnitsAt A.lab R) {a b c e : Finset ι}
    (hab : a ≤ b) (hce : c ≤ e) (l : a ≤ c) (r : e ≤ b)
    (x : X) (ha : x ∈ A.regularImage a) (hb : x ∈ A.regularImage b)
    (hc : x ∈ A.regularImage c) (he : x ∈ A.regularImage e) (hnb : x ∉ A.boundary) :
    Function.Bijective (HomologicalComplex.homologyMap
      ((relDiagram A R hU ⟨{x}, isCompact_singleton⟩).map hab hce l r) 0).hom := by
  have hreg := relTransfer_bij A R hU hab hce l r x ha hb hc he hnb
  have hsm : ∀ v, (HomologicalComplex.homologyMap
      ((relDiagram A R hU ⟨{x}, isCompact_singleton⟩).map hab hce l r) 0).hom v =
      VA.transitionWeight A.lab R hU b e • (HomologicalComplex.homologyMap
        ((VA.relTransfer A R a b l hce r).app ⟨{x}, isCompact_singleton⟩) 0).hom v := by
    intro v
    exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.homologyMap_of_smul _ _ _
      (fun _ _ => rfl) 0 v
  have hw := VA.transitionWeight_unit A.lab R hU b e
  refine ⟨fun u1 u2 hu => hreg.1 (hw.smul_left_cancel.1 ?_), fun v => ?_⟩
  · exact (hsm u1).symm.trans (hu.trans (hsm u2))
  · obtain ⟨u, hu⟩ := hreg.2 ((↑hw.unit⁻¹ : R) • v)
    refine ⟨u, (hsm u).trans ?_⟩
    rw [hu, smul_smul, IsUnit.mul_val_inv, one_smul]

/-- The `PureGluingProof.Local` hypothesis for `relDiagram A R hU` at a non-boundary point `x`. -/
private theorem relDiagram_local (hU : GA.UnitsAt A.lab R) (x : X) (hnb : x ∉ A.boundary) :
    Local (relDiagram A R hU ⟨{x}, isCompact_singleton⟩) {I : Finset ι | x ∈ A.regularImage I} where
  convex a b c hab hbc ha hc :=
    (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.regular_cover A).inter_subset hab hbc ⟨ha, hc⟩
  top := by
    rintro ⟨I, hI⟩
    set s := Finset.univ.filter fun J : Finset ι => x ∈ A.regularImage J with hs
    have hne : s.Nonempty := ⟨I, by simpa [hs] using hI⟩
    refine ⟨s.sup' hne id, ?_, fun a ha => ?_⟩
    · show x ∈ A.regularImage (s.sup' hne id)
      refine Finset.sup'_induction hne id (p := fun J => x ∈ A.regularImage J)
        (fun a ha b hb =>
          (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.regular_cover A).inter_subset_union
            a b ⟨ha, hb⟩) fun J hJ => ?_
      simpa [hs] using hJ
    · exact Finset.le_sup' id (by simpa [hs] using ha)
  zero a b hab hn z hz := by
    have hsub := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.stalk_vanish (R := R)
      A a b hU hab x (Or.inl hn)
    exact ex_get (ex_of_subsingleton (h := hsub) 0) (-1) 1 (by norm_num) (by norm_num) z hz
  surj a b c e hab hce l r ha hb hc he w hw := by
    refine surj_of_bijective ((relDiagram A R hU ⟨{x}, isCompact_singleton⟩).map hab hce l r) 0
      ?_ w hw
    exact relDiagram_map_bij A R hU hab hce l r x ha hb hc he hnb
  inj a b c e hab hce l r ha hb hc he u hu hv := by
    refine inj_of_bijective ((relDiagram A R hU ⟨{x}, isCompact_singleton⟩).map hab hce l r) 0
      ?_ u hu hv
    exact relDiagram_map_bij A R hU hab hce l r x ha hb hc he hnb

/-- `sliceChainMap A R I K` is a quasi-isomorphism without assuming `GA.LocallyOrientable`. -/
private theorem sliceChainMap_quasiIso (hU : GA.UnitsAt A.lab R) (I : Finset ι) (K : KSet X) :
    QuasiIso (sliceChainMap A R I K) := by
  obtain ⟨e⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab Finset.univ R
  refine ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.quasiIso_fixedMap
    A.lab Finset.univ _ _
    (sliceChainAct A R I K) (deformChainAct A R I I K) (sliceRawMap A R I K)
    (sliceRawMap_equivariant A R I K)
    (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul A R I K)
    (fun g h => deformChainAct_mul A R I I K g h)
    (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
    (ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU) (fun n => ?_)
  exact ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.slice_pair_isoK A R I K _ rfl _ n

end Helpers

theorem proved : EvaluatedBoundaryIndependence := by
  intro X ι _ _ _ _ _ d A R _ h u x W I y p w v z z' hz hz'
  set N := GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) with hNdef
  set K := pointK x with hKdef
  obtain ⟨hM1, a1, W1, hW1_eq, hW1_cls, hz1_eq⟩ := hz
  obtain ⟨hM2, a2, W2, hW2_eq, hW2_cls, hz2_eq⟩ := hz'
  -- Boundary point and boundary atlas
  have hx_bd : x ∈ A.boundary :=
    (A.compatible.2.2.2.2.2.2 ∅ I y.val.val (A.base x) p).1 y.property
  let x' : ↥A.boundary := ⟨x, hx_bd⟩
  have hbdK : bdK A K = ⟨{x'}, isCompact_singleton⟩ := bdK_pointK A x hx_bd
  have hx'_reg : x' ∈ (dA A).regularImage I :=
    (dA_regularImage_iff A I x').2 ⟨y.val.val, y.val.property, p⟩
  have hx'_nb : x' ∉ (dA A).boundary := fun h0 => h0
  have hN : (chainIndex (chainShift (dA A))).f N = 0 := by
    have h1 : (d + (GA.dimE A.lab Finset.univ : ℤ)) - (N : ℤ) = 1 := hM1
    change d - 1 + (GA.dimE A.lab Finset.univ : ℤ) - (N : ℤ) = 0
    omega
  -- Map W1, W2 to virtualRel (dA A) via coneProj ≫ bdIso
  let π := HA.coneProj ((virtualBoundaryArrow A R h).app K)
  let φ : HA.cone ((virtualBoundaryArrow A R h).app K) ⟶ (virtualRel (dA A) R h).obj (bdK A K) :=
    π ≫ (bdIso A R h K).hom
  let u1 := (HomologicalComplex.cyclesMap φ 0).hom W1
  let u2 := (HomologicalComplex.cyclesMap φ 0).hom W2
  have hu_cls : (((virtualRel (dA A) R h).obj (bdK A K)).homologyπ 0).hom u1 =
      (((virtualRel (dA A) R h).obj (bdK A K)).homologyπ 0).hom u2 := by
    have e1 := map_homologyπ φ 0 W1
    have e2 := map_homologyπ φ 0 W2
    exact e1.symm.trans ((congrArg (HomologicalComplex.homologyMap φ 0).hom
      (hW1_cls.symm.trans hW2_cls)).trans e2)
  -- Extract the slice chains and vertex cocycles for both representatives
  let σa1 := ((swapChains A R I K).f N).hom a1
  let σa2 := ((swapChains A R I K).f N).hom a2
  let Y1 : ((partialRel (dA A) R I I).obj (bdK A K)).X 0 :=
    ((twistedChains (dA A) R I I (bdK A K)).extendXIso (chainIndex (chainShift (dA A))) hN).inv.hom
      (((sliceChainMap (dA A) R I (bdK A K)).f N).hom σa1)
  let Y2 : ((partialRel (dA A) R I I).obj (bdK A K)).X 0 :=
    ((twistedChains (dA A) R I I (bdK A K)).extendXIso (chainIndex (chainShift (dA A))) hN).inv.hom
      (((sliceChainMap (dA A) R I (bdK A K)).f N).hom σa2)
  have hiu : ∀ (hM : (chainIndex (chainShift A)).f N = 1)
      (a : (boundarySliceChains A R I K).X N)
      (Wc : (HA.cone ((virtualBoundaryArrow A R h).app K)).cycles 0),
      (((HA.cone ((virtualBoundaryArrow A R h).app K)).iCycles 0).hom Wc).1 =
        ((HA.vertexIncl (bdDiagram A R h K) I).f 1).hom
          (((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).inv.hom
            (((boundarySliceChainMap A R I K).f N).hom a)) →
      (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom
          ((HomologicalComplex.cyclesMap φ 0).hom Wc) =
        HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0
          (((twistedChains (dA A) R I I (bdK A K)).extendXIso
              (chainIndex (chainShift (dA A))) hN).inv.hom
            (((sliceChainMap (dA A) R I (bdK A K)).f N).hom
              (((swapChains A R I K).f N).hom a))) := by
    intro hM a Wc hWc
    have h0 : (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom
          ((HomologicalComplex.cyclesMap φ 0).hom Wc) =
        fwd A R h K 0 ((((HA.cone ((virtualBoundaryArrow A R h).app K)).iCycles 0).hom Wc).1) :=
      hom_eq_apply R (HomologicalComplex.cyclesMap_i φ 0) Wc
    rw [h0, hWc]
    have hW : ((chainFwd A R I I K (bdK A K) (mem_bdK A K)).f N).hom
        (((boundarySliceChainMap A R I K).f N).hom a) =
        ((sliceChainMap (dA A) R I (bdK A K)).f N).hom (((swapChains A R I K).f N).hom a) :=
      hom_eq_apply R (congrArg (fun ψ => HomologicalComplex.Hom.f ψ N) (slice_square A R I K)) a
    let X0 : ((boundaryK A R I I).obj K).X 1 :=
      ((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).inv.hom
        (((boundarySliceChainMap A R I K).f N).hom a)
    have hsh : shF A R I I K (bdK A K) (mem_bdK A K) 0 1 rfl X0 =
        ((twistedChains (dA A) R I I (bdK A K)).extendXIso
            (chainIndex (chainShift (dA A))) hN).inv.hom
          (((sliceChainMap (dA A) R I (bdK A K)).f N).hom (((swapChains A R I K).f N).hom a)) := by
      refine (regradeShift_eq _ _ _ 1 0 _ N hM X0).trans ?_
      have hinv : ((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).hom.hom
            X0 = ((boundarySliceChainMap A R I K).f N).hom a :=
        hom_eq_apply R (Iso.inv_hom_id _) _
      exact congrArg ((twistedChains (dA A) R I I (bdK A K)).extendXIso
        (chainIndex (chainShift (dA A))) hN).inv.hom ((congrArg _ hinv).trans hW)
    have hfv := fwd_vertex A R h K I X0
    exact hfv.trans (congrArg (HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0) hsh)
  have hu1_eq : (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom u1 =
      HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0 Y1 := hiu hM1 a1 W1 hW1_eq
  have hu2_eq : (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom u2 =
      HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0 Y2 := hiu hM2 a2 W2 hW2_eq
  -- Both Y1, Y2 are 0-cocycles and σa1, σa2 lift to N-cycles in sliceChains (dA A)
  have hlift : ∀ (a : (boundarySliceChains A R I K).X N)
      (uc : ((virtualRel (dA A) R h).obj (bdK A K)).cycles 0),
      (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom uc =
        HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0
          (((twistedChains (dA A) R I I (bdK A K)).extendXIso
              (chainIndex (chainShift (dA A))) hN).inv.hom
            (((sliceChainMap (dA A) R I (bdK A K)).f N).hom
              (((swapChains A R I K).f N).hom a))) →
      ((((partialRel (dA A) R I I).obj (bdK A K)).d 0 1).hom
          (((twistedChains (dA A) R I I (bdK A K)).extendXIso
              (chainIndex (chainShift (dA A))) hN).inv.hom
            (((sliceChainMap (dA A) R I (bdK A K)).f N).hom
              (((swapChains A R I K).f N).hom a))) = 0) ∧
      ∃ zc : (sliceChains (dA A) R I (bdK A K)).cycles N,
        ((sliceChains (dA A) R I (bdK A K)).iCycles N).hom zc =
          ((swapChains A R I K).f N).hom a := by
    intro a uc huc
    let σa := ((swapChains A R I K).f N).hom a
    let Wv := ((sliceChainMap (dA A) R I (bdK A K)).f N).hom σa
    let Yv := ((twistedChains (dA A) R I I (bdK A K)).extendXIso
      (chainIndex (chainShift (dA A))) hN).inv.hom Wv
    have hdY : (((partialRel (dA A) R I I).obj (bdK A K)).d 0 1).hom Yv = 0 := by
      have h0 : (((virtualRel (dA A) R h).obj (bdK A K)).d 0 1).hom
          ((((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom uc) = 0 :=
        hom_eq_apply R (HomologicalComplex.iCycles_d ((virtualRel (dA A) R h).obj (bdK A K)) 0 1) uc
      have h1 : (((virtualRel (dA A) R h).obj (bdK A K)).d 0 1).hom
            (HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0 Yv) =
          HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 1
            ((((partialRel (dA A) R I I).obj (bdK A K)).d 0 1).hom Yv) :=
        hom_eq_apply R ((HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I).comm 0 1) Yv
      rw [huc, h1] at h0
      exact vertexInclAux_injective (relDiagram (dA A) R h (bdK A K)) I 1
        (h0.trans (map_zero _).symm)
    have hd : (sliceChains (dA A) R I (bdK A K)).d N ((ComplexShape.down ℕ).next N) σa = 0 := by
      refine next_cycle _ N σa fun k hk => ?_
      have hk1 : (chainIndex (chainShift (dA A))).f k = 1 := by
        have h1 : (d - 1 + (GA.dimE A.lab Finset.univ : ℤ)) - (N : ℤ) = 0 := hN
        change d - 1 + (GA.dimE A.lab Finset.univ : ℤ) - (k : ℤ) = 1
        omega
      have h2 : (((twistedChains (dA A) R I I (bdK A K)).d N k).hom Wv) = 0 := by
        have e1 := HomologicalComplex.extend_d_eq (twistedChains (dA A) R I I (bdK A K))
          (chainIndex (chainShift (dA A))) hN hk1
        have e2 := (hom_eq_apply R e1 Yv).symm.trans hdY
        have e3 : ((twistedChains (dA A) R I I (bdK A K)).extendXIso
              (chainIndex (chainShift (dA A))) hN).hom.hom Yv = Wv :=
          hom_eq_apply R (Iso.inv_hom_id _) Wv
        have e4 : ((twistedChains (dA A) R I I (bdK A K)).extendXIso
              (chainIndex (chainShift (dA A))) hk1).inv.hom
            (((twistedChains (dA A) R I I (bdK A K)).d N k).hom Wv) = 0 := by
          rw [← e3]
          exact e2
        have e5 := congrArg ((twistedChains (dA A) R I I (bdK A K)).extendXIso
          (chainIndex (chainShift (dA A))) hk1).hom.hom e4
        rw [map_zero] at e5
        exact (hom_eq_apply R (Iso.inv_hom_id _) _).symm.trans e5
      have h3 : ((sliceChainMap (dA A) R I (bdK A K)).f k).hom
          (((sliceChains (dA A) R I (bdK A K)).d N k).hom σa) = 0 :=
        (hom_eq_apply R ((sliceChainMap (dA A) R I (bdK A K)).comm N k) σa).symm.trans h2
      exact sliceChainMap_injective (dA A) R I (bdK A K) k (h3.trans (map_zero _).symm)
    obtain ⟨zc, hzc⟩ := ImplicitAtlas.Full.HA.Impl.LocalExcision.lift_cycle
      (sliceChains (dA A) R I (bdK A K)) N σa hd
    exact ⟨hdY, zc, hzc⟩
  obtain ⟨hdY1, zc1, hzc1⟩ := hlift a1 u1 hu1_eq
  obtain ⟨hdY2, zc2, hzc2⟩ := hlift a2 u2 hu2_eq
  -- Step 2: Apply PureGluingProof.stalk_inj to Y1 - Y2
  have hdiff_zero : (((virtualRel (dA A) R h).obj (bdK A K)).homologyπ 0).hom (u1 - u2) = 0 := by
    rw [map_sub, hu_cls, sub_self]
  obtain ⟨s, hs⟩ := (homologyπ_eq_zero_iff 0 (u1 - u2)).mp hdiff_zero
  have hs_diff : (((virtualRel (dA A) R h).obj (bdK A K)).d (-1) 0).hom s =
      HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0 (Y1 - Y2) := by
    refine hs.trans ?_
    change (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom (u1 - u2) = _
    rw [map_sub, hu1_eq, hu2_eq, map_sub]
  have hdY12 : (((partialRel (dA A) R I I).obj (bdK A K)).d 0 1).hom (Y1 - Y2) = 0 := by
    rw [map_sub, hdY1, hdY2, sub_self]
  have hY_coboundary : ∃ v0 : ((partialRel (dA A) R I I).obj (bdK A K)).X (-1),
      (((partialRel (dA A) R I I).obj (bdK A K)).d (-1) 0).hom v0 = Y1 - Y2 := by
    have hstep : ∀ (K' : KSet ↥A.boundary) (hK' : K' = ⟨{x'}, isCompact_singleton⟩)
        (Y : ((partialRel (dA A) R I I).obj K').X 0),
        (((partialRel (dA A) R I I).obj K').d 0 1).hom Y = 0 →
        (∃ s' : ((virtualRel (dA A) R h).obj K').X (-1),
          (((virtualRel (dA A) R h).obj K').d (-1) 0).hom s' =
            HA.vertexInclAux (relDiagram (dA A) R h K') I 0 Y) →
        ∃ v0 : ((partialRel (dA A) R I I).obj K').X (-1),
          (((partialRel (dA A) R I I).obj K').d (-1) 0).hom v0 = Y := by
      intro K' hK'
      subst hK'
      intro Y hYd ⟨s', hs'⟩
      have hloc := relDiagram_local (dA A) R h x' hx'_nb
      have hne : ∀ (a b : Finset ι) (hab : a ≤ b) (i : ℤ), i ≠ 0 →
          Ex ((relDiagram (dA A) R h ⟨{x'}, isCompact_singleton⟩).obj a b hab) i :=
        fun a b hab i hi =>
          ex_of_subsingleton
            (h := (ImplicitAtlas.Full.VA.PartialPurity.purity (dA A) a b R h hab).1.2.1 x' i hi) i
      have hs'' : HA.flagD (relDiagram (dA A) R h ⟨{x'}, isCompact_singleton⟩) (-2 + 1) s' =
          HA.flagSumIn (relDiagram (dA A) R h ⟨{x'}, isCompact_singleton⟩) 0 (-2 + 1 + 1)
            (HA.flagIn (relDiagram (dA A) R h ⟨{x'}, isCompact_singleton⟩) 0 0
              (HA.vertexFlag I) Y) := by
        have e' := HA.totalDiagram_d (relDiagram (dA A) R h ⟨{x'}, isCompact_singleton⟩) (-2 + 1)
        exact (congrArg (fun f => f s') e').symm.trans hs'
      exact stalk_inj (relDiagram (dA A) R h ⟨{x'}, isCompact_singleton⟩) hloc hne
        (HA.vertexFlag I) hx'_reg Y hYd s' hs''
    exact hstep (bdK A K) hbdK (Y1 - Y2) hdY12 ⟨s, hs_diff⟩
  -- Step 3: Pull [Y1] = [Y2] back to [zc1] = [zc2] in (sliceChains (dA A) R I (bdK A K)).homology N
  let w01 := (HomologicalComplex.cyclesMap (sliceChainMap (dA A) R I (bdK A K)) N).hom zc1
  let w02 := (HomologicalComplex.cyclesMap (sliceChainMap (dA A) R I (bdK A K)) N).hom zc2
  let c1' := ((twistedChains (dA A) R I I (bdK A K)).extendCyclesIso
    (chainIndex (chainShift (dA A))) hN).inv.hom w01
  let c2' := ((twistedChains (dA A) R I I (bdK A K)).extendCyclesIso
    (chainIndex (chainShift (dA A))) hN).inv.hom w02
  have hc1'_i : (((partialRel (dA A) R I I).obj (bdK A K)).iCycles 0).hom c1' = Y1 := by
    have hw01 : ((twistedChains (dA A) R I I (bdK A K)).iCycles N).hom w01 =
        ((sliceChainMap (dA A) R I (bdK A K)).f N).hom σa1 :=
      (hom_eq_apply R (HomologicalComplex.cyclesMap_i (sliceChainMap (dA A) R I (bdK A K)) N)
        zc1).trans (congrArg ((sliceChainMap (dA A) R I (bdK A K)).f N).hom hzc1)
    exact (hom_eq_apply R (HomologicalComplex.extendCyclesIso_inv_iCycles
      (twistedChains (dA A) R I I (bdK A K)) (chainIndex (chainShift (dA A))) hN) w01).trans
      (congrArg _ hw01)
  have hc2'_i : (((partialRel (dA A) R I I).obj (bdK A K)).iCycles 0).hom c2' = Y2 := by
    have hw02 : ((twistedChains (dA A) R I I (bdK A K)).iCycles N).hom w02 =
        ((sliceChainMap (dA A) R I (bdK A K)).f N).hom σa2 :=
      (hom_eq_apply R (HomologicalComplex.cyclesMap_i (sliceChainMap (dA A) R I (bdK A K)) N)
        zc2).trans (congrArg ((sliceChainMap (dA A) R I (bdK A K)).f N).hom hzc2)
    exact (hom_eq_apply R (HomologicalComplex.extendCyclesIso_inv_iCycles
      (twistedChains (dA A) R I I (bdK A K)) (chainIndex (chainShift (dA A))) hN) w02).trans
      (congrArg _ hw02)
  have hc'_eq : (((partialRel (dA A) R I I).obj (bdK A K)).homologyπ 0).hom c1' =
      (((partialRel (dA A) R I I).obj (bdK A K)).homologyπ 0).hom c2' := by
    obtain ⟨v0, hv0⟩ := hY_coboundary
    have h0 : (((partialRel (dA A) R I I).obj (bdK A K)).homologyπ 0).hom (c1' - c2') = 0 :=
      (homologyπ_eq_zero_iff 0 (c1' - c2')).mpr ⟨v0, hv0.trans (by
        change Y1 - Y2 = (((partialRel (dA A) R I I).obj (bdK A K)).iCycles 0).hom (c1' - c2')
        rw [map_sub, hc1'_i, hc2'_i])⟩
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have htw_eq : ((twistedChains (dA A) R I I (bdK A K)).homologyπ N).hom w01 =
      ((twistedChains (dA A) R I I (bdK A K)).homologyπ N).hom w02 := by
    have e1 := hom_eq_apply R (HomologicalComplex.homologyπ_extendHomologyIso_inv
      (twistedChains (dA A) R I I (bdK A K)) (chainIndex (chainShift (dA A))) hN) w01
    have e2 := hom_eq_apply R (HomologicalComplex.homologyπ_extendHomologyIso_inv
      (twistedChains (dA A) R I I (bdK A K)) (chainIndex (chainShift (dA A))) hN) w02
    have hinv_eq : ((twistedChains (dA A) R I I (bdK A K)).extendHomologyIso
          (chainIndex (chainShift (dA A))) hN).inv.hom
          (((twistedChains (dA A) R I I (bdK A K)).homologyπ N).hom w01) =
        ((twistedChains (dA A) R I I (bdK A K)).extendHomologyIso
          (chainIndex (chainShift (dA A))) hN).inv.hom
          (((twistedChains (dA A) R I I (bdK A K)).homologyπ N).hom w02) :=
      e1.trans (hc'_eq.trans e2.symm)
    have hbij := (ConcreteCategory.isIso_iff_bijective
      ((twistedChains (dA A) R I I (bdK A K)).extendHomologyIso
        (chainIndex (chainShift (dA A))) hN).inv).mp inferInstance
    exact hbij.1 hinv_eq
  have hzc_eq : ((sliceChains (dA A) R I (bdK A K)).homologyπ N).hom zc1 =
      ((sliceChains (dA A) R I (bdK A K)).homologyπ N).hom zc2 := by
    haveI : QuasiIso (sliceChainMap (dA A) R I (bdK A K)) :=
      sliceChainMap_quasiIso (dA A) R h I (bdK A K)
    haveI : IsIso (HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N) :=
      inferInstance
    have hbij := (ConcreteCategory.isIso_iff_bijective
      (HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N)).mp inferInstance
    have e1 := hom_eq_apply R (HomologicalComplex.homologyπ_naturality
      (sliceChainMap (dA A) R I (bdK A K)) N) zc1
    have e2 := hom_eq_apply R (HomologicalComplex.homologyπ_naturality
      (sliceChainMap (dA A) R I (bdK A K)) N) zc2
    exact hbij.1 (e1.trans (htw_eq.trans e2.symm))
  -- Step 4: Push [zc1] = [zc2] forward to boundarySlicePair A R I y via edgeSwap
  let y' : (dA A).Regular I :=
    GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I y
  have p' : GA.Foot (dA A).transitions ∅ I y'.val ((dA A).base x') :=
    (GA.foot_boundary_iff A (I := ∅) (J := I) y'.val ((dA A).base x')).mpr p
  let Φ := (GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I).prodCongr
    (Homeomorph.refl (GA.E A.lab (Finset.univ \ I)))
  let swapPair : boundarySlicePair A R I y ⟶ slicePair (dA A) R I y' :=
    HA.pairMap R _ _ ⟨Φ, Φ.continuous⟩ (fun m hm hc => hm (Φ.injective hc))
  have hsq : swapChains A R I K ≫
        (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
            (obsCross A R u I w v) ≫
          toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
            (slice_point_mem (dA A) I (bdK A K) x' (Set.mem_singleton x) y' p')) =
      (evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) (obsCross A R u I w v) ≫
        toPoint (boundarySliceSupport A I K) (y, 0)
          (boundarySlice_point_mem A I K x (Set.mem_singleton x) y p)) ≫ swapPair := by
    have e1 : swapChains A R I K ≫
          evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
            (obsCross A R u I w v) =
        evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) (obsCross A R u I w v) ≫
          swapRaw A R I K :=
      evalChains_natural _ _ _ _ _ _ _ _ _
    have e2 : swapRaw A R I K ≫ toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
            (slice_point_mem (dA A) I (bdK A K) x' (Set.mem_singleton x) y' p') =
        toPoint (boundarySliceSupport A I K) (y, 0)
          (boundarySlice_point_mem A I K x (Set.mem_singleton x) y p) ≫ swapPair := by
      dsimp only [swapPair]
      unfold swapRaw toPoint
      rw [HA.pairMap_comp, HA.pairMap_comp]
      exact VA.RelativePartial.pairCongr fun _ => rfl
    rw [← Category.assoc, e1, Category.assoc, e2, ← Category.assoc]
  have hpush : ∀ (a : (boundarySliceChains A R I K).X N)
      (ζ : (boundarySlicePair A R I y).cycles N)
      (zc : (sliceChains (dA A) R I (bdK A K)).cycles N),
      ((sliceChains (dA A) R I (bdK A K)).iCycles N).hom zc = ((swapChains A R I K).f N).hom a →
      ((boundarySlicePair A R I y).iCycles N).hom ζ =
        ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) (obsCross A R u I w v) ≫
          toPoint (boundarySliceSupport A I K) (y, 0)
            (boundarySlice_point_mem A I K x (Set.mem_singleton x) y p)).f N).hom a →
      HA.pointHomeomorph R Φ (y, (0 : GA.E A.lab (Finset.univ \ I))) N
          (((boundarySlicePair A R I y).homologyπ N).hom ζ) =
        (HomologicalComplex.homologyMap
          (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x' (Set.mem_singleton x) y' p')) N).hom
          (((sliceChains (dA A) R I (bdK A K)).homologyπ N).hom zc) := by
    intro a ζ zc hzc hζ
    have l1 : (HomologicalComplex.cyclesMap
          (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x' (Set.mem_singleton x) y' p')) N).hom zc =
        (HomologicalComplex.cyclesMap swapPair N).hom ζ := by
      apply (ModuleCat.mono_iff_injective ((slicePair (dA A) R I y').iCycles N)).mp inferInstance
      refine (hom_eq_apply R (HomologicalComplex.cyclesMap_i _ N) zc).trans ?_
      refine Eq.trans ?_ (hom_eq_apply R (HomologicalComplex.cyclesMap_i swapPair N) ζ).symm
      refine (congrArg ((evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
            (obsCross A R u I w v) ≫
          toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
            (slice_point_mem (dA A) I (bdK A K) x' (Set.mem_singleton x) y' p')).f N).hom
        hzc).trans ?_
      refine (hom_eq_apply R (congrArg (fun ψ => HomologicalComplex.Hom.f ψ N) hsq) a).trans ?_
      exact congrArg (swapPair.f N).hom hζ.symm
    have l2 := hom_eq_apply R (HomologicalComplex.homologyπ_naturality
      (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
          (obsCross A R u I w v) ≫
        toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
          (slice_point_mem (dA A) I (bdK A K) x' (Set.mem_singleton x) y' p')) N) zc
    have l3 := hom_eq_apply R (HomologicalComplex.homologyπ_naturality swapPair N) ζ
    exact (l3.trans ((congrArg ((slicePair (dA A) R I y').homologyπ N).hom l1.symm).trans l2.symm))
  apply (HA.pointHomeomorph R Φ (y, (0 : GA.E A.lab (Finset.univ \ I))) N).injective
  rw [hpush a1 z zc1 hzc1 hz1_eq, hpush a2 z' zc2 hzc2 hz2_eq, hzc_eq]

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerChainComparison.Independence
end

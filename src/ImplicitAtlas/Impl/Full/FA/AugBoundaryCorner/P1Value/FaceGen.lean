import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.Crit
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.Slice
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.ConeHomology

/-!
# The face step over an abstract stratified atlas

If the cone class at a point of a face is represented by the pushforward of a relative cycle of
the face and has a known boundary value, then the relative cycle has the corresponding value.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

section Wrap

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (φ : VirtualCone A R h) (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)
  (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
  (he : GA.CompatibleIdentification A R O e) (hlo : GA.LocallyOrientable A)
  (hja : IsAbsoluteOrientationIdentification A R h O u e ja)

include he hlo hja φ in
/-- `key_boundary_loc` with a free chain degree. -/
theorem key_boundary_deg (x : X) (I : Finset ι) (y : GA.BoundaryRegular A I)
    (p : GA.Foot A.transitions ∅ I y.val.val (A.base x)) (n : ℕ)
    (hn : n = GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))
    (hM : (chainIndex (chainShift A)).f n = 1)
    (a : (boundarySliceChains A R I (pointK x)).X n)
    (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0)
    (hWx : (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).1 =
        ((HA.vertexIncl (bdDiagram A R h (pointK x)) I).f (0 + 1)).hom
          (((boundaryChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hM).inv.hom
            (((boundarySliceChainMap A R I (pointK x)).f _).hom a)))
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R)
    (ζ : (boundarySlicePair A R I y).cycles n)
    (hζ : ((boundarySlicePair A R I y).iCycles n).hom ζ =
          ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I (pointK x))
              (obsCross A R u I w v) ≫
            toPoint (boundarySliceSupport A I (pointK x)) (y, 0)
              (boundarySlice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f n).hom a) :
    HEq (((boundarySlicePair A R I y).homologyπ n).hom ζ)
      (HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
        (GA.regDim A I - 1) (GA.dimE A.lab (Finset.univ \ I))
        ((eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom
          (e I x y.val p (ptVal A R h φ O ja x
            (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx)) w)
              ⊗ₜ[R] v)) := by
  subst hn
  exact heq_of_eq (key_boundary_loc A R h φ O u e ja he hlo hja x I y p hM a Wx hWx w v ζ hζ)

end Wrap

theorem smul_castL_heq {W : Type} [TopologicalSpace W] {R : Type} [CommRing R] (y : W) {n m : ℕ}
    (h : n = m) (a b : R) (z : HA.pointH R y n) :
    HEq (a • b • ImplicitAtlas.Full.GA.UniversalIdent.castL (R := R) y h z) (a • b • z) := by
  subst h
  rfl

section PushExtend

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] {t s : S} (hts : t < s)
  (K0 : KSet ↥(closedStratum SA.baseStrata t)) (K1 : KSet ↥(closedStratum SA.baseStrata s))
  (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
    (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ K0.1)
  (k : ℤ) (hk : SA.baseStrata.dim s = SA.baseStrata.dim t + k)

theorem pushVert_extend (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) (n : ℕ)
    (hN : (chainIndex (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).f n = m)
    (hM : (chainIndex (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).f n = m')
    (y : (twistedChains (closedAtlas SA hv t) R I J K0).X n) :
    pushVert SA hv R hts K0 K1 hK k hk I J m m' e
        (((twistedChains (closedAtlas SA hv t) R I J K0).extendXIso
          (chainIndex (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
            hN).inv.hom y) =
      ((boundaryChains (closedAtlas SA hv s) R I J K1).extendXIso
          (chainIndex (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
            hM).inv.hom (((pushFix SA hv R hts K0 K1 hK I J).f n).hom y) := by
  unfold pushVert
  have hi : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (n : ℤ) = m := hN
  erw [regradeShift_eq _ _ _ _ _ _ _ hi]
  refine congrArg _ (congrArg _ ?_)
  exact iso_hom_inv _ _

end PushExtend

theorem t2_of_metric (M : Type) [MetricSpace M] : T2Space M :=
  ⟨fun x y h => by
    have hd : 0 < dist x y := dist_pos.2 h
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
      Metric.mem_ball_self (by positivity), Metric.ball_disjoint_ball (by linarith)⟩⟩

theorem t2_E {ι : Type} (L : GA.Labels.{0, 0} ι) (I : Finset ι) : T2Space (GA.E L I) := by
  have h : ∀ a : ↥I, T2Space (L.E a.val) := fun a => t2_of_metric (L.E a.val)
  exact @Pi.t2Space ↥I (fun a => L.E a.val) _ h

section FaceGen

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] {t s : S} (hts : t < s)

theorem face_gen_hK (x0 : ↥(closedStratum SA.baseStrata t)) (x1 : ↥(closedStratum SA.baseStrata s))
    (h01 : x0.val = x1.val) :
    ∀ z ∈ (pointK x1).1, ∀ hz : SA.baseStrata.level z.val ≤ t,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ (pointK x0).1 := by
  intro z hz hl
  have e : z = x1 := Set.mem_singleton_iff.1 hz
  refine Set.mem_singleton_iff.2 (Subtype.ext ?_)
  change z.val = x0.val
  rw [e, h01]

theorem face_gen
    (hcov : ∀ u, t ≤ u → u < s → u = t)
    (hk : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (h : GA.UnitsAt SA.atlas.lab R)
    (x0 : ↥(closedStratum SA.baseStrata t)) (x1 : ↥(closedStratum SA.baseStrata s))
    (h01 : x0.val = x1.val)
    (u0 : GA.NormalProductLaws (closedAtlas SA hv t) R)
    (u1 : GA.NormalProductLaws (closedAtlas SA hv s) R)
    (O' : GA.OrientationSystem ↥(closedStratum SA.baseStrata s) R)
    (e' : GA.OrientationIdentification (closedAtlas SA hv s) R O')
    (he' : GA.CompatibleIdentification (closedAtlas SA hv s) R O' e')
    (hlo : GA.LocallyOrientable (closedAtlas SA hv s))
    (φ1 : VirtualCone (closedAtlas SA hv s) R h)
    (ja1 : HA.KArrow (HA.degreeZero (virtualAbs (closedAtlas SA hv s) R h))
      (orientationComplex O' ∅))
    (hja1 : IsAbsoluteOrientationIdentification (closedAtlas SA hv s) R h O' u1 e' ja1)
    (zl : ((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)).cycles 0)
    (σ : R) (hσ : σ * σ = 1)
    (Wx0 : (HA.cone ((virtualBoundaryArrow (closedAtlas SA hv s) R h).app (pointK x1))).cycles 0)
    (hWx0 : (((HA.cone ((virtualBoundaryArrow (closedAtlas SA hv s) R h).app
        (pointK x1))).iCycles 0).hom Wx0).1 =
      σ • pushTot SA hv R hts (pointK x0) (pointK x1) (face_gen_hK SA x0 x1 h01) 1 hk h 0 1
        (by norm_num)
        ((((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)).iCycles 0).hom zl))
    (int : ∀ (I : Finset ι) (y : (closedAtlas SA hv t).Regular I),
      GA.Foot (closedAtlas SA hv t).transitions ∅ I y.val ((closedAtlas SA hv t).base x0) →
      y.val ∉ (closedAtlas SA hv t).charts.bd I →
      GA.ObsLine (closedAtlas SA hv t).lab I R →
      GA.interiorLine (closedAtlas SA hv t) I y R → Prop)
    (hP : ∀ I y p hy w cc, int I y p hy w cc →
      ∃ (hdeg : GA.regDim (closedAtlas SA hv t) I = GA.regDim (closedAtlas SA hv s) I - 1)
        (cR : HA.pointH R y (GA.regDim (closedAtlas SA hv t) I)) (ρ : R),
        cc = ρ • cR ∧ ∀ (p1 : GA.Foot (closedAtlas SA hv s).transitions ∅ I
            (kappaReg SA hv hts I y).val.val ((closedAtlas SA hv s).base x1)),
          HEq ((eqToHom (GA.chartLine_of_bd (closedAtlas SA hv s) I
              (kappaReg SA hv hts I y).val (kappaReg SA hv hts I y).property R)).hom
              (e' I x1 (kappaReg SA hv hts I y).val p1
                (ptVal (closedAtlas SA hv s) R h φ1 O' ja1 x1
                  (((HA.cone ((virtualBoundaryArrow (closedAtlas SA hv s) R h).app
                    (pointK x1))).homologyπ 0).hom Wx0)) w))
            (σ • ρ • HA.pointMap R y (kappaReg SA hv hts I y)
              (GA.regDim (closedAtlas SA hv t) I) (kappaReg SA hv hts I)
              (kappaReg_mapsTo SA hv hts I y) cR)) :
    CornerValue.IsRelValueAt (closedAtlas SA hv t) R h u0 x0 zl int := by
  intro I y p hy hN b zx hzx hom w l hl v ζ hζ
  obtain ⟨hdeg, cR, ρ, hcc, HB⟩ := hP I y p hy w l hl
  -- the boundary representative
  obtain ⟨c', hc'⟩ := (ImplicitAtlas.Full.HA.CompactCech.NormConeSeq.homologyπ_eq_iff_boundary
    ((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)) 0 zx zl).1 hom.symm
  have hK := face_gen_hK SA x0 x1 h01
  let C1 := HA.cone ((virtualBoundaryArrow (closedAtlas SA hv s) R h).app (pointK x1))
  let P := fun (q q' : ℤ) (hq : q' = q + 1) =>
    pushTot SA hv R hts (pointK x0) (pointK x1) hK 1 hk h q q' hq
  let ξ : C1.X (0 - 1) :=
    (((-(σ • P (0 - 1) 0 (by norm_num) c')) :
        ((virtualBd (closedAtlas SA hv s) R h).obj (pointK x1)).X (0 - 1 + 1)),
      (0 : ((virtualRel (closedAtlas SA hv s) R h).obj (pointK x1)).X (0 - 1)))
  let Wx : C1.cycles 0 := Wx0 + (C1.toCycles (0 - 1) 0).hom ξ
  have hWxπ : (C1.homologyπ 0).hom Wx = (C1.homologyπ 0).hom Wx0 := by
    have z0 : (C1.homologyπ 0).hom ((C1.toCycles (0 - 1) 0).hom ξ) = 0 :=
      ConcreteCategory.congr_hom (C1.toCycles_comp_homologyπ (0 - 1) 0) ξ
    change (C1.homologyπ 0).hom (Wx0 + (C1.toCycles (0 - 1) 0).hom ξ) = _
    rw [map_add, z0, add_zero]
  have hξ : ((C1.d (0 - 1) 0).hom ξ).1 = σ • P 0 1 (by norm_num)
      ((((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)).d (0 - 1) 0).hom c') := by
    have h1 : ((C1.d (0 - 1) 0).hom ξ).1 =
        -(((virtualBd (closedAtlas SA hv s) R h).obj (pointK x1)).d 0 1).hom
          (-(σ • P (0 - 1) 0 (by norm_num) c')) := by
      have := HA.cone_d ((virtualBoundaryArrow (closedAtlas SA hv s) R h).app (pointK x1)) (0 - 1)
      change ((C1.d (0 - 1) (0 - 1 + 1)).hom ξ).1 = _
      rw [this]
      refine (congrArg Prod.fst (HA.coneD_apply _ (0 - 1) _ _)).trans ?_
      rw [HA.shiftSign_one, neg_one_smul]
      rfl
    rw [h1, map_neg, map_smul, neg_neg]
    refine congrArg (σ • ·) ?_
    have h2 := pushTot_d SA hv R hts (pointK x0) (pointK x1) hK 1 hk h (0 - 1) 0 (by norm_num) c'
    refine Eq.trans ?_ (h2.trans ?_)
    · change (((HA.totalDiagram _).d 0 (0 + 1)).hom _) = _
      erw [HA.totalDiagram_d]
      rfl
    · change P 0 1 (by norm_num) _ = P 0 1 (by norm_num) _
      refine congrArg _ ?_
      change _ = (((HA.totalDiagram _).d (0 - 1) (0 - 1 + 1)).hom c')
      erw [HA.totalDiagram_d]
      rfl
  have hiW : ((C1.iCycles 0).hom Wx).1 = σ • P 0 1 (by norm_num)
      ((((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)).iCycles 0).hom zx) := by
    have h1 : (C1.iCycles 0).hom Wx = (C1.iCycles 0).hom Wx0 + (C1.d (0 - 1) 0).hom ξ := by
      change (C1.iCycles 0).hom (Wx0 + (C1.toCycles (0 - 1) 0).hom ξ) = _
      rw [map_add]
      congr 1
      exact ConcreteCategory.congr_hom (C1.toCycles_i (0 - 1) 0) ξ
    rw [h1, Prod.fst_add, hWx0, hξ, ← smul_add]
    refine congrArg (σ • ·) ?_
    refine (map_add (P 0 1 (by norm_num)) _ _).symm.trans (congrArg _ ?_)
    rw [hc']
    abel
  -- the slice representative on the boundary
  have hN' : (chainIndex (chainShift (closedAtlas SA hv s))).f
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I)) = 1 := by
    have e0 : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) -
        ((GA.regDim (closedAtlas SA hv t) I +
          GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I) : ℕ) : ℤ) = 0 := hN
    change SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ) -
        ((GA.regDim (closedAtlas SA hv t) I +
          GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I) : ℕ) : ℤ) = 1
    omega
  let a := σ • ((kappaCh SA hv R hts (pointK x0) (pointK x1) hK I).f
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom b
  have hWx : ((C1.iCycles 0).hom Wx).1 =
      ((HA.vertexIncl (bdDiagram (closedAtlas SA hv s) R h (pointK x1)) I).f (0 + 1)).hom
        (((boundaryChains (closedAtlas SA hv s) R I I (pointK x1)).extendXIso
          (chainIndex (chainShift (closedAtlas SA hv s))) hN').inv.hom
          (((boundarySliceChainMap (closedAtlas SA hv s) R I (pointK x1)).f _).hom a)) := by
    rw [hiW, hzx]
    have v1 := pushTot_vertex SA hv R hts (pointK x0) (pointK x1) hK 1 hk h I 0 1 (by norm_num)
    refine (congrArg (σ • ·) (v1 _)).trans ?_
    have v2 := pushVert_extend SA hv R hts (pointK x0) (pointK x1) hK 1 hk I I 0 1 (by norm_num)
      _ hN hN'
    refine (congrArg (fun z => σ • (((HA.vertexIncl (bdDiagram
      (closedAtlas SA hv s) R h (pointK x1)) I).f 1).hom z)) (v2 _)).trans ?_
    have v3 := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I)))
      (sliceChainMap_push SA hv R hts (pointK x0) (pointK x1) hK I)) b
    refine (congrArg (fun z => σ • (((HA.vertexIncl (bdDiagram
      (closedAtlas SA hv s) R h (pointK x1)) I).f 1).hom
        (((boundaryChains (closedAtlas SA hv s) R I I (pointK x1)).extendXIso
          (chainIndex (chainShift (closedAtlas SA hv s))) hN').inv.hom z))) v3).trans ?_
    unfold a
    erw [map_smul, map_smul, map_smul]
    rfl
  -- the local classes
  have hyb : y ∈ {y : (closedAtlas SA hv t).Regular I |
      y.val ∉ (closedAtlas SA hv t).charts.bd I} := hy
  haveI : T2Space ((closedAtlas SA hv t).charts.space I) :=
    (closedAtlas SA hv t).charts.hausdorff I
  haveI : T2Space ((closedAtlas SA hv s).charts.space I) :=
    (closedAtlas SA hv s).charts.hausdorff I
  have hfg : Set.MapsTo (kappaSl SA hv hts I)
      {(y, (0 : GA.E (closedAtlas SA hv t).lab (Finset.univ \ I)))}ᶜ
      {(kappaReg SA hv hts I y,
        (0 : GA.E (closedAtlas SA hv t).lab (Finset.univ \ I)))}ᶜ := by
    intro m hm e
    apply hm
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Prod.ext (kappaReg_injective SA hv hts I e1) e2
  let ζa := σ • (HomologicalComplex.cyclesMap (HA.pairMap R _ _ (kappaSl SA hv hts I) hfg)
    (GA.regDim (closedAtlas SA hv t) I +
      GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom ζ
  have hab : ((boundarySlicePair (closedAtlas SA hv s) R I (kappaReg SA hv hts I y)).iCycles
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom ζa =
      σ • ((HA.pairMap R _ _ (kappaSl SA hv hts I) hfg).f
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom
        (((slicePair (closedAtlas SA hv t) R I y).iCycles
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom ζ) := by
    unfold ζa
    erw [map_smul]
    refine congrArg (σ • ·) ?_
    exact ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (HA.pairMap R _ _ (kappaSl SA hv hts I) hfg)
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))) ζ
  have p1 : GA.Foot (closedAtlas SA hv s).transitions ∅ I
      (kappaReg SA hv hts I y).val.val ((closedAtlas SA hv s).base x1) := by
    have p0 := (foot_closed SA hv t ∅ I y.val ((closedAtlas SA hv t).base x0)).1 p
    refine (foot_closed SA hv s ∅ I _ _).2 ?_
    change GA.Foot SA.atlas.transitions ∅ I y.val.val (SA.atlas.base x1.val)
    rw [← h01]
    exact p0
  have hζa : ((boundarySlicePair (closedAtlas SA hv s) R I (kappaReg SA hv hts I y)).iCycles
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom ζa =
      ((evalChains (closedAtlas SA hv s).lab Finset.univ _
          (boundarySliceChainAct (closedAtlas SA hv s) R I (pointK x1))
          (obsCross (closedAtlas SA hv s) R u1 I w v) ≫
        toPoint (boundarySliceSupport (closedAtlas SA hv s) I (pointK x1))
          (kappaReg SA hv hts I y, 0)
          (boundarySlice_point_mem _ I (pointK x1) x1 (Set.mem_singleton x1)
            (kappaReg SA hv hts I y) p1)).f
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom a := by
    rw [hab, hζ]
    have k1 := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I)))
      (kappaCh_eval SA hv R hts (pointK x0) (pointK x1) hK I
        (obsCross (closedAtlas SA hv t) R u0 I w v) (y, 0)
        (slice_point_mem _ I (pointK x0) x0 (Set.mem_singleton x0) y p)
        (boundarySlice_point_mem (closedAtlas SA hv s) I (pointK x1) x1
          (Set.mem_singleton x1) (kappaReg SA hv hts I y) p1) hfg)) b
    unfold a
    erw [map_smul]
    exact congrArg (σ • ·) k1.symm
  have key := key_boundary_deg (closedAtlas SA hv s) R h φ1 O' u1 e' ja1 he' hlo hja1 x1 I
    (kappaReg SA hv hts I y) p1 _
    (show GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I) =
      GA.regDim (closedAtlas SA hv s) I - 1 +
        GA.dimE (closedAtlas SA hv s).lab (Finset.univ \ I) by rw [hdeg]; rfl)
    hN' a Wx hWx w v ζa hζa
  rw [hWxπ] at key
  have hW : IsOpen {y : (closedAtlas SA hv t).Regular I |
      y.val ∉ (closedAtlas SA hv t).charts.bd I} :=
    interior_isOpen SA hv I
  have hemb := kappaReg_isOpenEmbedding SA hv hts I hcov
  have hT : T2Space (GA.E (closedAtlas SA hv t).lab (Finset.univ \ I)) :=
    t2_E (closedAtlas SA hv t).lab (Finset.univ \ I)
  have hfg' : Set.MapsTo (ContinuousMap.prodMap (kappaReg SA hv hts I)
      (ContinuousMap.id (GA.E (closedAtlas SA hv t).lab (Finset.univ \ I))))
      {(y, 0)}ᶜ {(kappaReg SA hv hts I y, 0)}ᶜ := hfg
  have hinj : ∀ n, Function.Injective (HA.pointMap R (y, 0)
      (kappaReg SA hv hts I y, 0) n
      (ContinuousMap.prodMap (kappaReg SA hv hts I)
        (ContinuousMap.id (GA.E (closedAtlas SA hv t).lab (Finset.univ \ I)))) hfg') :=
    fun n => (prod_bijective R (kappaReg SA hv hts I) _ hW hemb y hyb 0 n hfg').1
  rw [hcc]
  exact face_core R u1.leibniz y (kappaReg SA hv hts I y) 0
    (kappaReg SA hv hts I) (kappaReg_mapsTo SA hv hts I y)
    (GA.regDim (closedAtlas SA hv t) I) (GA.regDim (closedAtlas SA hv s) I - 1)
    (GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I)) hdeg hfg' hinj σ hσ ζ ζa hab cR ρ
    _ v (HB p1) key

end FaceGen

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

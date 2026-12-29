import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Orientation
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Identify
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Normal
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Sheaf
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ChartTransport
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackOrient
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientCore

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

section PullbackFrames

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {lab : GA.Labels.{0,0} ι}
  {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {P : GA.PreAtlas X lab} {S : GA.PreAtlas Z lab} (A : Union.Piece P S) {d : ℤ}
  (hP : P.Valid d) (hS : S.Valid d)

private abbrev AP (hP : P.Valid d) := GA.Atlas.ofPre P hP
private abbrev AS (hS : S.Valid d) := GA.Atlas.ofPre S hS

theorem pullback_equivariant (hΓ : ∀ a : ι, Subsingleton (lab.Γ a))
    (hbdP : ∀ I, P.charts.bd I = ∅)
    (OC : GA.OrientationSystem Z R)
    (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC) :
    GA.EquivariantIdentification (GA.Atlas.ofPre P hP) R
      (pullbackOrientationSystem A.j A.hj OC) (pullbackFrames A hP hS hbdP OC eC) := by
  have hsub : ∀ I : Finset ι, Subsingleton (GA.Gamma (GA.Atlas.ofPre P hP).lab I) := fun I =>
    ⟨fun g₁ g₂ => funext fun a => by
      haveI : Subsingleton ((GA.Atlas.ofPre P hP).lab.Γ a.val) := hΓ a.val
      exact Subsingleton.elim (g₁ a) (g₂ a)⟩
  constructor
  · intro I x y p g p' v w
    haveI := hsub I
    obtain rfl : g = 1 := Subsingleton.elim g 1
    have hobs : (GA.obsLineAction (R := R) (GA.Atlas.ofPre P hP).lab I 1).hom w = w := by
      rw [GA.obsLineAction_one]; rfl
    have htr := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.chartTransportId
      (A := GA.Atlas.ofPre P hP) (R := R) (I := I) y
    rw [hobs, htr]
    have hpeq : ∀ (z : (GA.Atlas.ofPre P hP).Regular I) (hz : z = y)
        (pz : GA.Foot (GA.Atlas.ofPre P hP).transitions ∅ I z.val ((GA.Atlas.ofPre P hP).base x)),
        pullbackFrames A hP hS hbdP OC eC I x z pz v w =
          (eqToHom (GA.chartLine_congr (GA.Atlas.ofPre P hP) I hz).symm).hom
            (pullbackFrames A hP hS hbdP OC eC I x y p v w) := by
      rintro z rfl pz
      rfl
    exact hpeq _ (GA.regularAct_one (GA.Atlas.ofPre P hP) I y) p'
  · intro I x y p g hstab v w
    haveI := hsub I
    obtain rfl : g = 1 := Subsingleton.elim g 1
    have hobs : (GA.obsLineAction (R := R) (GA.Atlas.ofPre P hP).lab I 1).hom w = w := by
      rw [GA.obsLineAction_one]; rfl
    have hch : (GA.chartLineAction (R := R) (GA.Atlas.ofPre P hP) I y 1 hstab).hom
        (pullbackFrames A hP hS hbdP OC eC I x y p v w) =
        pullbackFrames A hP hS hbdP OC eC I x y p v w := by
      rw [GA.chartLineAction_one]; rfl
    rw [hobs, hch]

/-- Push forward a `NormalModel` along the open embedding `A.reg hP hS`. -/
def piecePushModel (hbdP : ∀ I, P.charts.bd I = ∅)
    {I J : Finset ι} (h : I ⊆ J)
    (y : (GA.Atlas.ofPre P hP).Regular I) (z : (GA.Atlas.ofPre P hP).Regular J)
    (pS : GA.Foot (GA.Atlas.ofPre S hS).transitions I J (A.reg hP hS J z).val (A.reg hP hS I y).val)
    (c : GA.NormalModel (GA.Atlas.ofPre P hP) I J y z) :
    GA.NormalModel (GA.Atlas.ofPre S hS) I J (A.reg hP hS I y) (A.reg hP hS J z) :=
  haveI : Nonempty ((GA.Atlas.ofPre P hP).Regular J) := ⟨z⟩
  haveI : Nonempty ((GA.Atlas.ofPre P hP).Regular I) := ⟨y⟩
  let eJ := IsOpenEmbedding.toPartialHomeomorph _ (A.reg_openEmbedding hP hS J)
  let eI := IsOpenEmbedding.toPartialHomeomorph _ (A.reg_openEmbedding hP hS I)
  let k : PartialHomeomorph ((GA.Atlas.ofPre S hS).Regular J)
      ((GA.Atlas.ofPre S hS).Regular I × GA.E lab (J \ I)) :=
    eJ.symm.trans (c.chart.trans (eI.prod (PartialHomeomorph.refl (GA.E lab (J \ I)))))
  have hsrc : ∀ w, w ∈ k.source → ∃ z' ∈ c.chart.source, A.reg hP hS J z' = w := fun w hw =>
    ⟨eJ.symm w, hw.2.1, eJ.right_inv hw.1⟩
  have hmem : ∀ z' ∈ c.chart.source, A.reg hP hS J z' ∈ k.source := by
    intro z' hz'
    have e1 : eJ.symm (A.reg hP hS J z') = z' := eJ.left_inv (Set.mem_univ _)
    refine ⟨eJ.map_source (Set.mem_univ z'), ?_, ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
    show eJ.symm (A.reg hP hS J z') ∈ c.chart.source
    rw [e1]; exact hz'
  have hval : ∀ z' : (GA.Atlas.ofPre P hP).Regular J,
      k (A.reg hP hS J z') = (A.reg hP hS I (c.chart z').1, (c.chart z').2) := by
    intro z'
    have e1 : eJ.symm (A.reg hP hS J z') = z' := eJ.left_inv (Set.mem_univ _)
    change (eI (c.chart (eJ.symm (A.reg hP hS J z'))).1,
      (c.chart (eJ.symm (A.reg hP hS J z'))).2) = _
    rw [e1]; rfl
  { projection := ((GA.Atlas.ofPre S hS).lifts I J h (A.reg hP hS J z).val
      (A.reg hP hS I y).val pS (A.reg hP hS I y).property).2.1
    chart := k
    atSource := hmem z c.atSource
    atPoint := by rw [hval, c.atPoint]
    normal := by
      intro w hw
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      have hcoord : GA.added (GA.Atlas.ofPre S hS).charts I J (A.reg hP hS J z').val =
          GA.added (GA.Atlas.ofPre P hP).charts I J z'.val := by
        funext a
        exact A.E.coord J ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ z'.val
      rw [hcoord]
      exact c.normal z' hz'
    slice := by
      intro w hw h0
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      have h0' : z'.val ∈ GA.extraZero (GA.Atlas.ofPre P hP).charts I J := fun a ha =>
        (A.E.coord J a z'.val).symm.trans (h0 a ha)
      exact (A.E.foot I J z'.val _).mpr ⟨(c.chart z').1.val, rfl, c.slice z' hz' h0'⟩
    boundary := by
      intro w hw
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval, ← A.reg_bd hP hS J z', ← A.reg_bd hP hS I (c.chart z').1]
      exact c.boundary z' hz' }

theorem piecePushModel_apply (hbdP : ∀ I, P.charts.bd I = ∅)
    {I J : Finset ι} (h : I ⊆ J)
    (y : (GA.Atlas.ofPre P hP).Regular I) (z : (GA.Atlas.ofPre P hP).Regular J)
    (pS : GA.Foot (GA.Atlas.ofPre S hS).transitions I J (A.reg hP hS J z).val (A.reg hP hS I y).val)
    (c : GA.NormalModel (GA.Atlas.ofPre P hP) I J y z)
    (w : (GA.Atlas.ofPre P hP).Regular J) :
    (piecePushModel A hP hS hbdP h y z pS c).chart (A.reg hP hS J w) =
      (A.reg hP hS I (c.chart w).1, (c.chart w).2) := by
  haveI : Nonempty ((GA.Atlas.ofPre P hP).Regular J) := ⟨z⟩
  haveI : Nonempty ((GA.Atlas.ofPre P hP).Regular I) := ⟨y⟩
  have e1 : (IsOpenEmbedding.toPartialHomeomorph _ (A.reg_openEmbedding hP hS J)).symm
      (A.reg hP hS J w) = w :=
    (IsOpenEmbedding.toPartialHomeomorph _ (A.reg_openEmbedding hP hS J)).left_inv (Set.mem_univ _)
  change (IsOpenEmbedding.toPartialHomeomorph _ (A.reg_openEmbedding hP hS I)
      (c.chart ((IsOpenEmbedding.toPartialHomeomorph _ (A.reg_openEmbedding hP hS J)).symm
        (A.reg hP hS J w))).1,
    (c.chart ((IsOpenEmbedding.toPartialHomeomorph _ (A.reg_openEmbedding hP hS J)).symm
      (A.reg hP hS J w))).2) = _
  rw [e1]; rfl

theorem pullback_normalCompatible (hbdP : ∀ I, P.charts.bd I = ∅)
    (OC : GA.OrientationSystem Z R)
    (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC)
    (heC : GA.NormalCompatible (GA.Atlas.ofPre S hS) R OC eC) :
    GA.NormalCompatible (GA.Atlas.ofPre P hP) R
      (pullbackOrientationSystem A.j A.hj OC) (pullbackFrames A hP hS hbdP OC eC) := by
  obtain ⟨uS, _, _, _, _, _, compat⟩ := heC
  let uP : GA.NormalComparisonLaws (GA.Atlas.ofPre P hP) R :=
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
        ι X d (GA.Atlas.ofPre P hP) R,
      ImplicitAtlas.Full.GA.Impl.Comparison.extension_bijective_of_rankOne
        (GA.Atlas.ofPre P hP) R _
        (ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι X d (GA.Atlas.ofPre P hP) R).1⟩
  refine ⟨uP, ImplicitAtlas.Full.GA.Impl.OrientationExistence.normalModelExistence
      (GA.Atlas.ofPre P hP),
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent (GA.Atlas.ofPre P hP) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_equivariant (GA.Atlas.ofPre P hP) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_comp (GA.Atlas.ofPre P hP) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_identity (GA.Atlas.ofPre P hP) R, ?_⟩
  intro I J h y z x pI pJI c v
  have pS : GA.Foot (GA.Atlas.ofPre S hS).transitions I J
      (A.reg hP hS J z).val (A.reg hP hS I y).val :=
    (A.E.foot I J z.val _).mpr ⟨y.val, rfl, pJI⟩
  have pJ := ((GA.Atlas.ofPre P hP).compatible.2.1 ∅ I J (Finset.empty_subset I) h z.val
    ((GA.Atlas.ofPre P hP).base x)).mpr ⟨y.val, pJI, pI⟩
  have hy : y.val ∉ (GA.Atlas.ofPre P hP).charts.bd I := by
    show y.val ∉ P.charts.bd I; rw [hbdP I]; exact Set.not_mem_empty _
  have hz : z.val ∉ (GA.Atlas.ofPre P hP).charts.bd J := by
    show z.val ∉ P.charts.bd J; rw [hbdP J]; exact Set.not_mem_empty _
  have hy' : (A.reg hP hS I y).val ∉ (GA.Atlas.ofPre S hS).charts.bd I := fun h' =>
    hy ((A.reg_bd hP hS I y).2 h')
  have hz' : (A.reg hP hS J z).val ∉ (GA.Atlas.ofPre S hS).charts.bd J := fun h' =>
    hz ((A.reg_bd hP hS J z).2 h')
  let cS := piecePushModel A hP hS hbdP h y z pS c
  have hid : ∀ (k : ℕ) (hm : Set.MapsTo (ContinuousMap.id (GA.E lab (J \ I)))
        {(0 : GA.E lab (J \ I))}ᶜ {(0 : GA.E lab (J \ I))}ᶜ)
      (b : HA.pointH R (0 : GA.E lab (J \ I)) k),
      HA.pointMap R (0 : GA.E lab (J \ I)) (0 : GA.E lab (J \ I)) k
        (ContinuousMap.id _) hm b = b :=
    fun k hm b => ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_pointMap_id R
      (0 : GA.E lab (J \ I)) k (ContinuousMap.id _) (fun _ => rfl) hm b
  have hdecomp : ∀ (a : GA.chartLine (GA.Atlas.ofPre P hP) I y R) (nn : GA.ObsLine lab (J \ I) R),
      pieceKappa (R := R) A hP hS hbdP J z
          ((GA.chartDecomposition (GA.Atlas.ofPre P hP) R uP.toNormalProductLaws I J h y z pJI c).symm
            (a ⊗ₜ[R] nn)) =
        (GA.chartDecomposition (GA.Atlas.ofPre S hS) R uS.toNormalProductLaws I J h
            (A.reg hP hS I y) (A.reg hP hS J z) pS cS).symm
          (pieceKappa (R := R) A hP hS hbdP I y a ⊗ₜ[R] nn) := by
    intro a nn
    have hn : GA.regDim (GA.Atlas.ofPre S hS) J =
        GA.regDim (GA.Atlas.ofPre S hS) I + GA.dimE lab (J \ I) :=
      GA.Impl.BoundaryExact.regDim_split (GA.Atlas.ofPre S hS) I J h (A.reg hP hS I y)
    have hEqCancel : ∀ {M N : ModuleCat.{0} R} (e : M = N) (x : N),
        (eqToHom e).hom ((eqToHom e.symm).hom x) = x := by
      intro M N e x; subst e; rfl
    rw [GA.Impl.BoundaryExact.chartDecomposition_symm_interior
        (GA.Atlas.ofPre P hP) R uP.toNormalProductLaws I J h y z pJI c hy hz hn,
      GA.Impl.BoundaryExact.chartDecomposition_symm_interior
        (GA.Atlas.ofPre S hS) R uS.toNormalProductLaws I J h
        (A.reg hP hS I y) (A.reg hP hS J z) pS cS hy' hz' hn]
    have hkapJ : ∀ (xJ : HA.pointH R z (GA.regDim (GA.Atlas.ofPre P hP) J)),
        pieceKappa (R := R) A hP hS hbdP J z
          ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) J z hz R).symm).hom xJ) =
        (eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre S hS) J (A.reg hP hS J z) hz' R).symm).hom
          (HA.pointMap R z (A.reg hP hS J z) (GA.regDim (GA.Atlas.ofPre P hP) J) (A.reg hP hS J)
            (fun _ hx h0 => hx (Set.mem_singleton_iff.mpr (A.reg_injective hP hS J
              (Set.mem_singleton_iff.mp h0)))) xJ) := fun xJ => by
      have h1 := pieceKappa_not_bd (R := R) A hP hS hbdP J z hz hz'
        (fun _ hx h0 => hx (Set.mem_singleton_iff.mpr (A.reg_injective hP hS J
          (Set.mem_singleton_iff.mp h0))))
        ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) J z hz R).symm).hom xJ)
      rw [hEqCancel] at h1
      have h2 := congrArg
        (eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre S hS) J (A.reg hP hS J z) hz' R).symm).hom h1
      have hEqCancel' : ∀ {M N : ModuleCat.{0} R} (e : M = N) (x : M),
          (eqToHom e.symm).hom ((eqToHom e).hom x) = x := by
        intro M N e x; subst e; rfl
      rw [hEqCancel'] at h2
      exact h2
    rw [hkapJ]
    refine congrArg _ ?_
    have hsq := GA.Impl.ComparisonModel.cm_cross_square R uS.excision uS.leibniz
      c.chart cS.chart (A.reg hP hS J) (A.reg hP hS I) (ContinuousMap.id _)
      (A.reg_injective hP hS I) (fun _ _ e => e) rfl z c.atSource y c.atPoint
      (A.reg hP hS J z) rfl cS.atSource (A.reg hP hS I y) rfl cS.atPoint
      (fun w _ _ => congrArg Prod.snd (piecePushModel_apply A hP hS hbdP h y z pS c w))
      (fun w _ _ _ => congrArg Prod.fst (piecePushModel_apply A hP hS hbdP h y z pS c w))
      (GA.regDim (GA.Atlas.ofPre S hS) J) (GA.regDim (GA.Atlas.ofPre S hS) I)
      (GA.dimE lab (J \ I)) hn
      (uP.interior I J h y z pJI c hy)
      (uS.interior I J h (A.reg hP hS I y) (A.reg hP hS J z) pS cS hy')
      (fun _ hx h0 => hx (Set.mem_singleton_iff.mpr (A.reg_injective hP hS J
        (Set.mem_singleton_iff.mp h0))))
      (fun _ hx h0 => hx (Set.mem_singleton_iff.mpr (A.reg_injective hP hS I
        (Set.mem_singleton_iff.mp h0))))
      (fun _ hx e => hx e)
      ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) I y hy R)).hom a) nn
    refine hsq.trans ?_
    have hid' := hid (GA.dimE lab (J \ I)) (fun _ hx e => hx e) nn
    rw [show (HA.pointMap R (0 : GA.E (GA.Atlas.ofPre P hP).lab (J \ I))
          (0 : GA.E (GA.Atlas.ofPre P hP).lab (J \ I)) (GA.dimE lab (J \ I))
          (ContinuousMap.id _) (fun _ hx e => hx e)) nn = nn from hid']
    rw [pieceKappa_not_bd (R := R) A hP hS hbdP I y hy hy'
      (fun _ hx h0 => hx (Set.mem_singleton_iff.mpr (A.reg_injective hP hS I
        (Set.mem_singleton_iff.mp h0)))) a]
    rfl
  have key : GA.normalExtension (GA.Atlas.ofPre P hP) R uP.toNormalProductLaws I J h y z pJI c
      (pullbackFrames A hP hS hbdP OC eC I x y pI v) =
      pullbackFrames A hP hS hbdP OC eC J x z pJ v := by
    apply LinearMap.ext
    intro o
    apply (pieceKappa (R := R) A hP hS hbdP J z).injective
    let vS := (pullbackStalkEquiv A.j A.hj OC.openModule x).symm v
    have hA := compat I J h (A.reg hP hS I y) (A.reg hP hS J z) (A.j x)
      (A.reg_foot hP hS I x y pI) pS cS vS
    have hA' : GA.normalExtension (GA.Atlas.ofPre S hS) R uS.toNormalProductLaws I J h
        (A.reg hP hS I y) (A.reg hP hS J z) pS cS
        (eC I (A.j x) (A.reg hP hS I y) (A.reg_foot hP hS I x y pI) vS) =
        eC J (A.j x) (A.reg hP hS J z) (A.reg_foot hP hS J x z pJ) vS := by
      rw [hA]
      exact (LinearEquiv.ofBijective _
        (uS.extension_bijective I J h (A.reg hP hS I y) (A.reg hP hS J z) pS cS)).apply_symm_apply _
    have hA'' := LinearMap.congr_fun hA' o
    have hfr : ∀ (K : Finset ι) (u : (GA.Atlas.ofPre P hP).Regular K)
        (pK : GA.Foot (GA.Atlas.ofPre P hP).transitions ∅ K u.val ((GA.Atlas.ofPre P hP).base x))
        (w : GA.ObsLine lab K R),
        pieceKappa (R := R) A hP hS hbdP K u (pullbackFrames A hP hS hbdP OC eC K x u pK v w) =
          eC K (A.j x) (A.reg hP hS K u) (A.reg_foot hP hS K x u pK) vS w := fun K u pK w =>
      (pieceKappa (R := R) A hP hS hbdP K u).apply_symm_apply _
    refine Eq.trans ?_ (hfr J z pJ o).symm
    refine Eq.trans ?_ hA''
    rw [GA.Impl.Comparison.normalExtension_apply, GA.Impl.Comparison.normalExtension_apply]
    have hobs : GA.obsDecomposition (GA.Atlas.ofPre P hP) R uP.toNormalProductLaws I J h o =
        GA.obsDecomposition (GA.Atlas.ofPre S hS) R uS.toNormalProductLaws I J h o := rfl
    rw [hobs]
    generalize GA.obsDecomposition (GA.Atlas.ofPre S hS) R uS.toNormalProductLaws I J h o = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul w nn =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      refine (hdecomp _ nn).trans ?_
      rw [hfr I y pI w]
  rw [← key]
  exact ((LinearEquiv.ofBijective _ (uP.extension_bijective I J h y z pJI c)).symm_apply_apply _).symm


end PullbackFrames

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end

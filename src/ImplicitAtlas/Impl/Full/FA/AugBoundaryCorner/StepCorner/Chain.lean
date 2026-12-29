import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.OrientMain
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotQiso
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainAlg
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainHelpers
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainRelief
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal.Slice
import ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.Basic

/-!
# Chain-level localization and excision descent for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER`

Proves `Chain.proved`: given `HasCornerBdDecomp`, `hloc1`, and a local boundary slice representative
`a0` of `W0'`, produces `Orient.CornerReliefMatch` between `Orient.orientCross ... (σ • c1) v`
and `[ζ0]`, structured into three modular private theorems (`step1_decomp`, `step2_loc1`,
`step3_descent`) plus singular-chain extraction via `ChainRelief`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotQiso
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainAlg
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainHelpers
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainRelief
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal
open ImplicitAtlas.Impl.Full.VA.SliceQuasiIso
open scoped Classical TensorProduct DirectSum

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Chain

private abbrev toBd1 {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
    (R : Type) [CommRing R] (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1))
    (z : ((virtualBd (closedAtlas SA hv s1) R hU).obj K).X 1) :
    ((virtualBd (closedAtlas SA hv s1) R hU).obj K).X 1 := z

private theorem strataDiagram_bd_eq {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
    (R : Type) [CommRing R] (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) :
    strataDiagram SA hv s1 R {r : S | r < s1} hU K =
      bdDiagram (closedAtlas SA hv s1) R hU K := rfl

private theorem strataBd_vertexIncl_apply {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
    (R : Type) [CommRing R] (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) (I : Finset ι)
    (x : ((boundaryK (closedAtlas SA hv s1) R I I).obj K).X 1) :
    toBd1 SA hv s1 R hU K
      (((HA.vertexIncl (strataDiagram SA hv s1 R {r : S | r < s1} hU K) I).f 1).hom x) =
    ((HA.vertexIncl (bdDiagram (closedAtlas SA hv s1) R hU K) I).f 1).hom x := rfl

private theorem strataBd_extendXIso_inv_d {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
    (R : Type) [CommRing R] (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) (I : Finset ι)
    {n m : ℕ} {i : ℤ}
    (hn : (chainIndex (chainShift (closedAtlas SA hv s1))).f n = i)
    (hm : (chainIndex (chainShift (closedAtlas SA hv s1))).f m = i + 1)
    (x : (boundaryChains (closedAtlas SA hv s1) R I I K).X n) :
    (((strataDiagram SA hv s1 R {r : S | r < s1} hU K).obj I I le_rfl).d i (i + 1)).hom
      (((boundaryChains (closedAtlas SA hv s1) R I I K).extendXIso
          (chainIndex (chainShift (closedAtlas SA hv s1))) hn).inv.hom x) =
    ((boundaryChains (closedAtlas SA hv s1) R I I K).extendXIso
        (chainIndex (chainShift (closedAtlas SA hv s1))) hm).inv.hom
      (((boundaryChains (closedAtlas SA hv s1) R I I K).d n m).hom x) :=
  extendXIso_inv_d (boundaryChains (closedAtlas SA hv s1) R I I K)
    (chainShift (closedAtlas SA hv s1)) hn hm x

private theorem strataBd_extendXIso_inv_map {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
    (R : Type) [CommRing R] (D_exc : Set S) (hD_sub : D_exc ⊆ {r : S | r < s1})
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (K : KSet ↥(closedStratum SA.baseStrata s1)) (I : Finset ι)
    {n : ℕ} {i : ℤ}
    (hn : (chainIndex (chainShift (closedAtlas SA hv s1))).f n = i)
    (x : (strataChains SA hv s1 R D_exc I I K).X n) :
    (((strataDiagramIncl SA hv s1 R hD_sub hU K).app I I le_rfl).f i).hom
      (((strataChains SA hv s1 R D_exc I I K).extendXIso
          (chainIndex (chainShift (closedAtlas SA hv s1))) hn).inv.hom x) =
    ((boundaryChains (closedAtlas SA hv s1) R I I K).extendXIso
        (chainIndex (chainShift (closedAtlas SA hv s1))) hn).inv.hom
      (((strataToBdChain SA hv R D_exc hD_sub I K).f n).hom x) :=
  extendXIso_inv_map (strataToBdChain SA hv R D_exc hD_sub I K)
    (chainShift (closedAtlas SA hv s1)) hn x

private theorem step1_decomp
    (c : GeomContext) (t : FlowTriple c.P) (s0 s1 u : c.F.X.Strata t)
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (p : c.F.X.obj t)
    (hx_lt : (c.F.toFlowCategoryDiagram.stratification t).level p < s0)
    (σ : c.R)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))).cycles 0)
    (W0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).cycles 0)
    (hdecomp : HasCornerBdDecomp c t hlt hcodim hs1 hs0 p hx_lt.le σ W1 W0)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
    (hM0 : (chainIndex (chainShift (closedA c.data t hs0))).f
      (GA.regDim (closedA c.data t hs0) I - 1 +
        GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)) = 1)
    (a0 : (boundarySliceChains (closedA c.data t hs0) c.R I
      (pointK (closedPt c t hs0 p hx_lt.le))).X
      (GA.regDim (closedA c.data t hs0) I - 1 +
        GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)))
    (W0' : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).cycles 0)
    (hW0'_fst : (((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
        (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).iCycles 0).hom
        W0').1 =
      ((HA.vertexIncl (bdDiagram (closedA c.data t hs0) c.R (c.data.units t u)
          (pointK (closedPt c t hs0 p hx_lt.le))) I).f (0 + 1)).hom
        (((boundaryChains (closedA c.data t hs0) c.R I I
            (pointK (closedPt c t hs0 p hx_lt.le))).extendXIso
            (chainIndex (chainShift (closedA c.data t hs0))) hM0).inv.hom
          (((boundarySliceChainMap (closedA c.data t hs0) c.R I
            (pointK (closedPt c t hs0 p hx_lt.le))).f _).hom a0)))
    (hW0_hom : ((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
        (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).homologyπ 0).hom W0 =
      ((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
        (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).homologyπ 0).hom W0')
    (hk1 : (c.subB.atlas t u).baseStrata.dim ⟨s1, hs1⟩ =
      (c.subB.atlas t u).baseStrata.dim ⟨s0, hs0⟩ + 1)
    (hm01 : (GA.regDim (closedA c.data t hs0) I - 1 +
        GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)) + 1 =
      GA.regDim (closedA c.data t hs0) I +
        GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))
    (hm1s : GA.regDim (closedA c.data t hs0) I +
        GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I) =
      GA.regDim (closedA c.data t hs1) I - 1 +
        GA.dimE (closedA c.data t hs1).lab (Finset.univ \ I))
    (hN0 : (chainIndex (chainShift (closedA c.data t hs0))).f
      (GA.regDim (closedA c.data t hs0) I +
        GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)) = 0)
    (hM1 : (chainIndex (chainShift (closedA c.data t hs1))).f
      (GA.regDim (closedA c.data t hs1) I - 1 +
        GA.dimE (closedA c.data t hs1).lab (Finset.univ \ I)) = 1) :
    ∃ (b0 : (sliceChains (closedA c.data t hs0) c.R I
        (pointK (closedPt c t hs0 p hx_lt.le))).X
        (GA.regDim (closedA c.data t hs0) I +
          GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)))
      (r_exc : (HA.totalDiagram (strataDiagram (c.subB.atlas t u) (c.data.valid t u)
        ⟨s1, hs1⟩ c.R
        {r : CornerStrata c.F.toFlowCategoryDiagram t u | r < ⟨s1, hs1⟩ ∧ r ≠ ⟨s0, hs0⟩}
        (c.data.units t u)
        (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))).X 1)
      (Ξ0 : ((virtualBd (closedA c.data t hs1) c.R (c.data.units t u)).obj
        (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le)))).X 0),
      ((boundarySliceChains (closedA c.data t hs0) c.R I
        (pointK (closedPt c t hs0 p hx_lt.le))).d
        (GA.regDim (closedA c.data t hs0) I - 1 +
          GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))
        ((ComplexShape.down ℕ).next
          (GA.regDim (closedA c.data t hs0) I - 1 +
            GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)))).hom a0 = 0 ∧
      ((sliceChains (closedA c.data t hs0) c.R I
        (pointK (closedPt c t hs0 p hx_lt.le))).d
        (GA.regDim (closedA c.data t hs0) I +
          GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))
        (GA.regDim (closedA c.data t hs0) I - 1 +
          GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom b0 =
        -(((boundarySliceInclChains (closedA c.data t hs0) c.R I
          (pointK (closedPt c t hs0 p hx_lt.le))).f
          (GA.regDim (closedA c.data t hs0) I - 1 +
            GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom a0) ∧
      (((HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
          (c.data.units t u)).app
          (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))).iCycles 0).hom W1).1 =
        (σ • toBd1 (c.subB.atlas t u) (c.data.valid t u) ⟨s1, hs1⟩ c.R (c.data.units t u) _
          (((HA.vertexIncl (bdDiagram (closedA c.data t hs1) c.R (c.data.units t u)
            (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le)))) I).f 1).hom
          (((boundaryChains (closedA c.data t hs1) c.R I I
              (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le)))).extendXIso
              (chainIndex (chainShift (closedA c.data t hs1))) hM1).inv.hom
            (((boundarySliceChainMap (closedA c.data t hs1) c.R I
                (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le)))).f _).hom
              ((eqToHom (congrArg (boundarySliceChains (closedA c.data t hs1) c.R I
                  (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le)))).X hm1s)).hom
                (((StepFinal.kappaCh (c.subB.atlas t u) (c.data.valid t u) c.R hlt
                    (pointK (closedPt c t hs0 p hx_lt.le))
                    (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le)))
                    (pointK_compat (c.subB.atlas t u) _ _ rfl) I).f _).hom b0)))))) +
        toBd1 (c.subB.atlas t u) (c.data.valid t u) ⟨s1, hs1⟩ c.R (c.data.units t u) _
          (((HA.totalMap (strataDiagramIncl (c.subB.atlas t u) (c.data.valid t u) ⟨s1, hs1⟩ c.R
            (show {r : CornerStrata c.F.toFlowCategoryDiagram t u | r < ⟨s1, hs1⟩ ∧ r ≠ ⟨s0, hs0⟩} ⊆
              {r : CornerStrata c.F.toFlowCategoryDiagram t u | r < ⟨s1, hs1⟩} from fun _ h => h.1)
            (c.data.units t u)
            (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))).f 1).hom r_exc) +
        (((virtualBd (closedA c.data t hs1) c.R (c.data.units t u)).obj
            (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le)))).d 0 1).hom Ξ0 := by
  let SA := c.subB.atlas t u
  let hv := c.data.valid t u
  let R := c.R
  let hU := c.data.units t u
  let t0 : CornerStrata c.F.toFlowCategoryDiagram t u := ⟨s0, hs0⟩
  let t1 : CornerStrata c.F.toFlowCategoryDiagram t u := ⟨s1, hs1⟩
  have ht01 : t0 < t1 := hlt
  let A0 := closedAtlas SA hv t0
  let A1 := closedAtlas SA hv t1
  let x0 := closedPt c t hs0 p hx_lt.le
  let x1 := closedPt c t hs1 p (hx_lt.le.trans hlt.le)
  let K0 := pointK x0
  let K1 := pointK x1
  have hK01 : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ K0.1 :=
    pointK_compat SA x0 x1 rfl
  have hk_eq : ((s0.codim : ℤ) - s1.codim) = 1 := by omega
  let m0 := GA.regDim A0 I - 1 + GA.dimE A0.lab (Finset.univ \ I)
  let m1 := GA.regDim A0 I + GA.dimE A0.lab (Finset.univ \ I)
  let m1s := GA.regDim A1 I - 1 + GA.dimE A1.lab (Finset.univ \ I)
  have hM0_int : SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (m0 : ℤ) = 1 := hM0
  let D_bd : Set (CornerStrata c.F.toFlowCategoryDiagram t u) := {r | r < t1}
  let D_exc : Set (CornerStrata c.F.toFlowCategoryDiagram t u) := {r | r < t1 ∧ r ≠ t0}
  have hD_sub : D_exc ⊆ D_bd := fun _ h => h.1
  have hD_lt0 : ∀ r : CornerStrata c.F.toFlowCategoryDiagram t u, r < t0 → r ∈ D_exc :=
    fun r hr => ⟨lt_trans hr ht01, ne_of_lt hr⟩
  have hD_other : ∀ (s : CornerStrata c.F.toFlowCategoryDiagram t u),
      s < t1 → s ≠ t0 → ∀ r, r ≤ s → r ∈ D_exc := by
    intro s hs1' hne0 r hrs
    refine ⟨lt_of_le_of_lt hrs hs1', fun hreq => ?_⟩
    subst hreq
    have hlt0 : s0 < s.1 := lt_of_le_of_ne hrs (Ne.symm (fun h => hne0 (Subtype.ext h)))
    have hc1 := FModule.Strata.codim_strictAnti hlt0
    have hc2 := FModule.Strata.codim_strictAnti (show s.1 < s1 from hs1')
    omega
  let C0 := HA.cone ((virtualBoundaryArrow A0 R hU).app K0)
  let C1 := HA.cone ((virtualBoundaryArrow A1 R hU).app K1)
  have hW0'_cyc : (C0.d 0 1).hom ((C0.iCycles 0).hom W0') = 0 :=
    congrArg (fun φ => φ.hom W0') (C0.iCycles_d 0 1)
  have hC0_d : ∀ (x : ((virtualBd A0 R hU).obj K0).X 1)
      (y : ((virtualRel A0 R hU).obj K0).X 0),
      (C0.d 0 1).hom (x, y) =
        (-(((virtualBd A0 R hU).obj K0).d 1 2).hom x,
          ((((virtualBoundaryArrow A0 R hU).app K0).f 1).hom x +
            (((virtualRel A0 R hU).obj K0).d 0 1).hom y)) := by
    intro x y
    change ((HA.cone ((virtualBoundaryArrow A0 R hU).app K0)).d 0 (0 + 1)).hom (x, y) = _
    rw [HA.cone_d]
    refine (HA.coneD_apply ((virtualBoundaryArrow A0 R hU).app K0) 0 x y).trans ?_
    rw [HA.shiftSign_one, neg_one_smul]; rfl
  have hW0'_d1 : (((virtualBd A0 R hU).obj K0).d 1 2).hom (((C0.iCycles 0).hom W0').1) = 0 := by
    have h1 := congrArg Prod.fst ((hC0_d _ _).symm.trans hW0'_cyc)
    exact neg_eq_zero.mp h1
  have hW0'_d2 : (((virtualBoundaryArrow A0 R hU).app K0).f 1).hom (((C0.iCycles 0).hom W0').1) +
      (((virtualRel A0 R hU).obj K0).d 0 1).hom (((C0.iCycles 0).hom W0').2) = 0 :=
    congrArg Prod.snd ((hC0_d _ _).symm.trans hW0'_cyc)
  have hda0 : ((boundarySliceChains A0 R I K0).d m0 ((ComplexShape.down ℕ).next m0)).hom a0 = 0 := by
    by_cases hm0_zero : m0 = 0
    · have hnext : (ComplexShape.down ℕ).next m0 = 0 := by
        rw [hm0_zero]
        exact ComplexShape.next_eq_self (ComplexShape.down ℕ) 0 (by intro hj; simp [ComplexShape.down] at hj)
      rw [hnext]
      exact congrArg (fun φ => φ.hom a0)
        ((boundarySliceChains A0 R I K0).shape m0 0 (by intro h; simp [ComplexShape.down] at h; omega))
    · have hpred : m0 - 1 + 1 = m0 := by omega
      have hnext : (ComplexShape.down ℕ).next m0 = m0 - 1 :=
        ComplexShape.next_eq' (ComplexShape.down ℕ) hpred
      rw [hnext]
      have hM0_prev : (chainIndex (chainShift A0)).f (m0 - 1) = 1 + 1 := by
        change SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - ((m0 - 1 : ℕ) : ℤ) = 2
        omega
      apply boundarySliceChainMap_injective A0 R hU I K0 (m0 - 1)
      rw [map_zero]
      have hbd_d : (((boundaryK A0 R I I).obj K0).d 1 2).hom
          (((boundaryChains A0 R I I K0).extendXIso (chainIndex (chainShift A0)) hM0).inv.hom
            (((boundarySliceChainMap A0 R I K0).f m0).hom a0)) = 0 := by
        apply vertexIncl_injective (bdDiagram A0 R hU K0) I 2
        rw [map_zero]
        have hcomm := congrArg (fun φ => φ.hom
            (((boundaryChains A0 R I I K0).extendXIso (chainIndex (chainShift A0)) hM0).inv.hom
              (((boundarySliceChainMap A0 R I K0).f m0).hom a0)))
          ((HA.vertexIncl (bdDiagram A0 R hU K0) I).comm 1 2)
        refine hcomm.symm.trans ?_
        change (((virtualBd A0 R hU).obj K0).d 1 2).hom
          (((HA.vertexIncl (bdDiagram A0 R hU K0) I).f (0 + 1)).hom
            (((boundaryChains A0 R I I K0).extendXIso (chainIndex (chainShift A0)) hM0).inv.hom
              (((boundarySliceChainMap A0 R I K0).f m0).hom a0))) = 0
        rw [← hW0'_fst]
        exact hW0'_d1
      have h1 := extendXIso_inv_d (boundaryChains A0 R I I K0) (chainShift A0) hM0 hM0_prev
        (((boundarySliceChainMap A0 R I K0).f m0).hom a0)
      have h2 : ((boundaryChains A0 R I I K0).d m0 (m0 - 1)).hom
          (((boundarySliceChainMap A0 R I K0).f m0).hom a0) = 0 := by
        have hinj : Function.Injective
            (((boundaryChains A0 R I I K0).extendXIso (chainIndex (chainShift A0)) hM0_prev).inv).hom :=
          (ConcreteCategory.isIso_iff_bijective
            ((boundaryChains A0 R I I K0).extendXIso (chainIndex (chainShift A0)) hM0_prev).inv).mp
            inferInstance |>.1
        apply hinj
        rw [map_zero, ← h1]
        exact hbd_d
      have hcomm := congrArg (fun φ => φ.hom a0)
        ((boundarySliceChainMap A0 R I K0).comm m0 (m0 - 1))
      exact hcomm.symm.trans h2
  have hx0_bd : x0 ∈ A0.boundary := by
    change SA.chartLevel ∅ (SA.atlas.base x0.val) < t0
    rw [SA.agree.2.1]
    change (c.subB.atlas t u).baseStrata.level ⟨p, hx_lt.le.trans hs0⟩ < ⟨s0, hs0⟩
    rw [c.subB.baseStrata_eq]
    exact hx_lt
  have hd_ia0 : ((sliceChains A0 R I K0).d m0 ((ComplexShape.down ℕ).next m0)).hom
      (-(((boundarySliceInclChains A0 R I K0).f m0).hom a0)) = 0 := by
    rw [map_neg]
    have hcomm := congrArg (fun φ => φ.hom a0)
      ((boundarySliceInclChains A0 R I K0).comm m0 ((ComplexShape.down ℕ).next m0))
    dsimp only at hcomm
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hcomm
    rw [hcomm, hda0, map_zero, neg_zero]
  obtain ⟨z_ia0, hz_ia0⟩ := lift_cycle_nat (sliceChains A0 R I K0) m0
    (-(((boundarySliceInclChains A0 R I K0).f m0).hom a0)) hd_ia0
  have hsub_sl := sliceChains_pointK_acyclic A0 R hU I x0 m0
    (by change SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (m0 : ℤ) ≠ 0; rw [hM0_int]; norm_num)
  have hz_ia0_zero : ((sliceChains A0 R I K0).homologyπ m0).hom z_ia0 = 0 :=
    hsub_sl.elim _ _
  rw [cycle_homologyπ_eq_zero_nat] at hz_ia0_zero
  obtain ⟨b0_raw, hb0_raw⟩ := hz_ia0_zero
  let b0 : (sliceChains A0 R I K0).X m1 :=
    (eqToHom (congrArg (sliceChains A0 R I K0).X hm01)).hom b0_raw
  have hdb0 : ((sliceChains A0 R I K0).d m1 m0).hom b0 =
      -(((boundarySliceInclChains A0 R I K0).f m0).hom a0) := by
    have hcast : ∀ (k : ℕ) (hk : m0 + 1 = k) (w : (sliceChains A0 R I K0).X (m0 + 1)),
        ((sliceChains A0 R I K0).d k m0).hom
          ((eqToHom (congrArg (sliceChains A0 R I K0).X hk)).hom w) =
        ((sliceChains A0 R I K0).d (m0 + 1) m0).hom w := by
      intro k hk w; subst hk; rfl
    exact (hcast m1 hm01 b0_raw).trans (hb0_raw.trans hz_ia0)
  let b0_vert : ((partialRel A0 R I I).obj K0).X 0 :=
    ((twistedChains A0 R I I K0).extendXIso (chainIndex (chainShift A0)) hN0).inv.hom
      (((sliceChainMap A0 R I K0).f m1).hom b0)
  let b0_tot : ((virtualRel A0 R hU).obj K0).X 0 :=
    ((HA.vertexIncl (relDiagram A0 R hU K0) I).f 0).hom b0_vert
  have hd_b0_tot : (((virtualRel A0 R hU).obj K0).d 0 1).hom b0_tot =
      -((((virtualBoundaryArrow A0 R hU).app K0).f 1).hom (((C0.iCycles 0).hom W0').1)) := by
    have h1 := congrArg (fun φ => φ.hom b0_vert)
      ((HA.vertexIncl (relDiagram A0 R hU K0) I).comm 0 1)
    refine h1.trans ?_
    change ((HA.vertexIncl (relDiagram A0 R hU K0) I).f 1).hom
      ((((regradeFunctor R (chainShift A0)).obj (twistedChains A0 R I I K0)).d 0 (0 + 1)).hom b0_vert) = _
    have h2 := extendXIso_inv_d (twistedChains A0 R I I K0) (chainShift A0) hN0 hM0
      (((sliceChainMap A0 R I K0).f m1).hom b0)
    rw [h2]
    have h3 := congrArg (fun φ => φ.hom b0) ((sliceChainMap A0 R I K0).comm m1 m0)
    dsimp only at h3
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h3
    rw [h3, hdb0, map_neg]
    have h4 := congrArg (fun φ => (φ.f m0).hom a0) (boundarySliceIncl_sliceChainMap A0 R I K0)
    dsimp only at h4
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at h4
    change ((HA.vertexIncl (relDiagram A0 R hU K0) I).f 1).hom
        (((twistedChains A0 R I I K0).extendXIso (chainIndex (chainShift A0)) hM0).inv.hom
          (-(((sliceChainMap A0 R I K0).f m0).hom
            (((boundarySliceInclChains A0 R I K0).f m0).hom a0)))) = _
    rw [h4, map_neg, map_neg]
    have h5 := extendXIso_inv_map (boundaryChainIncl A0 R I I K0) (chainShift A0) hM0
      (((boundarySliceChainMap A0 R I K0).f m0).hom a0)
    rw [← h5]
    have h6 := congrArg (fun φ => (φ.f 1).hom
        (((boundaryChains A0 R I I K0).extendXIso (chainIndex (chainShift A0)) hM0).inv.hom
          (((boundarySliceChainMap A0 R I K0).f m0).hom a0)))
      (ChainHelpers.vertexIncl_totalMap (bdDiagramArrow A0 R hU K0) I)
    dsimp only at h6
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at h6
    change -((HA.vertexIncl (relDiagram A0 R hU K0) I).f 1).hom
        ((((bdDiagramArrow A0 R hU K0).app I I (Finset.Subset.refl I)).f 1).hom
          (((boundaryChains A0 R I I K0).extendXIso (chainIndex (chainShift A0)) hM0).inv.hom
            (((boundarySliceChainMap A0 R I K0).f m0).hom a0))) = _
    rw [← h6]
    exact congrArg (fun z => -(((virtualBoundaryArrow A0 R hU).app K0).f 1).hom z) hW0'_fst.symm
  have hd_diff0 : (((virtualRel A0 R hU).obj K0).d 0 1).hom
      ((((C0.iCycles 0).hom W0').2) - b0_tot) = 0 := by
    rw [map_sub, hd_b0_tot, sub_neg_eq_add, add_comm]
    exact hW0'_d2
  obtain ⟨z_diff0, hz_diff0⟩ := lift_cocycle ((virtualRel A0 R hU).obj K0) 0 _ hd_diff0
  have hsub_rel0 := virtualRel_pointK_acyclic A0 R hU x0 hx0_bd 0
  have hz_diff0_zero : (((virtualRel A0 R hU).obj K0).homologyπ 0).hom z_diff0 = 0 :=
    hsub_rel0.elim _ _
  rw [cocycle_homologyπ_eq_zero] at hz_diff0_zero
  obtain ⟨η0, hη0⟩ := hz_diff0_zero
  have hW0'_2 : (((C0.iCycles 0).hom W0').2) =
      b0_tot + (((virtualRel A0 R hU).obj K0).d (0 - 1) 0).hom η0 := by
    rw [hη0, hz_diff0]; abel
  have hW0_sub_zero : (C0.homologyπ 0).hom (W0 - W0') = 0 := by
    rw [map_sub, hW0_hom, sub_self]
  rw [cocycle_homologyπ_eq_zero] at hW0_sub_zero
  obtain ⟨γ, hγ⟩ := hW0_sub_zero
  have hC0_dm1 : (C0.d (0 - 1) 0).hom γ =
      (-(((virtualBd A0 R hU).obj K0).d 0 1).hom γ.1,
        ((((virtualBoundaryArrow A0 R hU).app K0).f 0).hom γ.1 +
          (((virtualRel A0 R hU).obj K0).d (0 - 1) 0).hom γ.2)) := by
    change ((HA.cone ((virtualBoundaryArrow A0 R hU).app K0)).d (0 - 1) (0 - 1 + 1)).hom γ = _
    rw [HA.cone_d]
    refine (HA.coneD_apply ((virtualBoundaryArrow A0 R hU).app K0) (0 - 1) γ.1 γ.2).trans ?_
    rw [HA.shiftSign_one, neg_one_smul]; rfl
  have hW0_2 : (((C0.iCycles 0).hom W0).2) =
      b0_tot + ((((virtualBoundaryArrow A0 R hU).app K0).f 0).hom γ.1) +
        (((virtualRel A0 R hU).obj K0).d (0 - 1) 0).hom (η0 + γ.2) := by
    have h2 : (((C0.iCycles 0).hom W0).2) - (((C0.iCycles 0).hom W0').2) =
        ((((virtualBoundaryArrow A0 R hU).app K0).f 0).hom γ.1) +
          (((virtualRel A0 R hU).obj K0).d (0 - 1) 0).hom γ.2 := by
      have hsub := congrArg Prod.snd (hγ.trans (map_sub (C0.iCycles 0).hom W0 W0'))
      have hsub2 := congrArg Prod.snd hC0_dm1
      exact hsub.symm.trans hsub2
    rw [hW0'_2] at h2
    rw [map_add]
    calc (((C0.iCycles 0).hom W0).2)
        = ((((C0.iCycles 0).hom W0).2) - (b0_tot + (((virtualRel A0 R hU).obj K0).d (0 - 1) 0).hom η0)) +
            (b0_tot + (((virtualRel A0 R hU).obj K0).d (0 - 1) 0).hom η0) := by abel
      _ = _ := by rw [h2]; abel
  obtain ⟨rest, hW1_dec⟩ := hdecomp.exists_decomp
  let P01 := fun (q q' : ℤ) (hq : q' = q + 1) =>
    pushBdy SA hv R ht01 K0 K1 hK01 1 hk1 hU q q' hq
  have hP01_eq : ∀ z,
      pushBdy SA hv R ht01 K0 K1 hK01 ((s0.codim : ℤ) - s1.codim)
        (codim_dim (A := c.subB) t hlt.le hs1) hU 0 (0 + 1) (by omega) z =
      P01 0 1 (by norm_num) z := by
    intro z
    have aux : ∀ (k1 k2 : ℤ) (hk1' : SA.baseStrata.dim t1 = SA.baseStrata.dim t0 + k1)
        (hk2' : SA.baseStrata.dim t1 = SA.baseStrata.dim t0 + k2) (heq : k1 = k2)
        (hq1 : (0 : ℤ) + 1 = 0 + k1) (hq2 : (1 : ℤ) = 0 + k2),
        pushBdy SA hv R ht01 K0 K1 hK01 k1 hk1' hU 0 (0 + 1) hq1 z =
          pushBdy SA hv R ht01 K0 K1 hK01 k2 hk2' hU 0 1 hq2 z := by
      intro k1 k2 hk1' hk2' heq hq1 hq2; subst heq; rfl
    exact aux _ _ _ _ hk_eq _ _
  let r_rest : (HA.totalDiagram (strataDiagram SA hv t1 R D_exc hU K1)).X 1 :=
    ∑ s : {s : c.F.X.Strata t // s < s1 ∧ s ≠ s0 ∧
        (c.F.toFlowCategoryDiagram.stratification t).level p ≤ s},
      pushToStrata SA hv R D_exc
        (hD_other ⟨s.1, s.2.1.le.trans hs1⟩ s.2.1 (fun h => s.2.2.1 (congrArg Subtype.val h)))
        (pointK (closedPt c t (s.2.1.le.trans hs1) p s.2.2.2)) K1 s.2.1
        (pointK_compat SA _ x1 rfl)
        ((s.1.codim : ℤ) - s1.codim) (codim_dim (A := c.subB) t s.2.1.le hs1)
        hU (1 - ((s.1.codim : ℤ) - s1.codim)) 1 (by omega) (rest s)
  let r_γ : (HA.totalDiagram (strataDiagram SA hv t1 R D_exc hU K1)).X 1 :=
    σ • pushBdToStrata SA hv R D_exc hD_lt0 K0 K1 ht01 hK01 1 hk1 hU 0 1 (by norm_num) γ.1
  let r_exc : (HA.totalDiagram (strataDiagram SA hv t1 R D_exc hU K1)).X 1 := r_γ + r_rest
  let r_exc_bd : ((virtualBd A1 R hU).obj K1).X 1 :=
    ((HA.totalMap (strataDiagramIncl SA hv t1 R hD_sub hU K1)).f 1).hom r_exc
  let Ξ0 : ((virtualBd A1 R hU).obj K1).X 0 :=
    σ • P01 (0 - 1) 0 (by norm_num) (η0 + γ.2)
  let b0_bd : ((virtualBd A1 R hU).obj K1).X 1 :=
    ((HA.vertexIncl (bdDiagram A1 R hU K1) I).f 1).hom
      (((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1).inv.hom
        (((boundarySliceChainMap A1 R I K1).f m1s).hom
          ((eqToHom (congrArg (boundarySliceChains A1 R I K1).X hm1s)).hom
            (((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).f m1).hom b0))))
  have hW1_step1 : (((C1.iCycles 0).hom W1).1) =
      (σ • b0_bd) + r_exc_bd +
      (((virtualBd A1 R hU).obj K1).d 0 1).hom Ξ0 := by
    erw [hW1_dec]
    rw [hP01_eq, hW0_2, map_add, map_add, smul_add, smul_add]
    have hrest_eq : (((HA.totalMap (strataDiagramIncl SA hv t1 R hD_sub hU K1)).f 1).hom r_rest :
          ((virtualBd A1 R hU).obj K1).X 1) =
        ∑ s : {s : c.F.X.Strata t // s < s1 ∧ s ≠ s0 ∧
            (c.F.toFlowCategoryDiagram.stratification t).level p ≤ s},
          pushBdy SA hv R s.2.1
            (pointK (closedPt c t (s.2.1.le.trans hs1) p s.2.2.2)) K1
            (pointK_compat SA _ x1 rfl)
            ((s.1.codim : ℤ) - s1.codim) (codim_dim (A := c.subB) t s.2.1.le hs1)
            hU (1 - ((s.1.codim : ℤ) - s1.codim)) (0 + 1) (by omega) (rest s) := by
      dsimp only [r_rest]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact pushToStrata_incl SA hv R D_exc _ hD_sub _ K1 s.2.1 _ _ _ hU _ _ _ (rest s)
    have hγ_eq : (((HA.totalMap (strataDiagramIncl SA hv t1 R hD_sub hU K1)).f 1).hom r_γ :
          ((virtualBd A1 R hU).obj K1).X 1) =
        σ • P01 0 1 (by norm_num) ((((virtualBoundaryArrow A0 R hU).app K0).f 0).hom γ.1) := by
      dsimp only [r_γ]
      rw [map_smul]
      congr 1
      exact pushBdToStrata_incl SA hv R D_exc hD_lt0 hD_sub K0 K1 ht01 hK01 1 hk1 hU 0 1 _ γ.1
    have hΞ0_eq : (((virtualBd A1 R hU).obj K1).d 0 1).hom Ξ0 =
        σ • P01 0 1 (by norm_num) ((((virtualRel A0 R hU).obj K0).d (0 - 1) 0).hom (η0 + γ.2)) := by
      dsimp only [Ξ0]
      rw [map_smul]
      congr 1
      have h2 := StepFinal.pushBdy_d SA hv R ht01 K0 K1 hK01 1 hk1 hU (0 - 1) 0 (by norm_num) (η0 + γ.2)
      refine Eq.trans ?_ (h2.trans ?_)
      · change (((HA.totalDiagram _).d 0 (0 + 1)).hom _) = _
        erw [HA.totalDiagram_d]; rfl
      · change P01 0 1 (by norm_num) _ = P01 0 1 (by norm_num) _
        refine congrArg _ ?_
        change _ = (((HA.totalDiagram _).d (0 - 1) (0 - 1 + 1)).hom (η0 + γ.2))
        erw [HA.totalDiagram_d]; rfl
    have hb0_eq : P01 0 1 (by norm_num) b0_tot = b0_bd := by
      have v1 := StepFinal.pushBdy_vertex SA hv R ht01 K0 K1 hK01 1 hk1 hU I 0 1 (by norm_num) b0_vert
      refine v1.trans ?_
      have hM1' : (chainIndex (chainShift A1)).f m1 = 1 := by
        dsimp only [m1]; rw [hm1s]; exact hM1
      have v2 := StepFinal.pushBdyVert_extend SA hv R ht01 K0 K1 hK01 1 hk1 I I 0 1 (by norm_num)
        m1 hN0 hM1' (((sliceChainMap A0 R I K0).f m1).hom b0)
      refine congrArg ((HA.vertexIncl (bdDiagram A1 R hU K1) I).f 1).hom (v2.trans ?_)
      have v3 := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f m1)
        (StepFinal.sliceChainMap_push SA hv R ht01 K0 K1 hK01 I)) b0
      refine (congrArg _ v3).trans ?_
      have hcast : ∀ (k : ℕ) (hk : m1 = k) (hMk : (chainIndex (chainShift A1)).f k = 1),
          ((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1').inv.hom
            (((boundarySliceChainMap A1 R I K1).f m1).hom
              (((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).f m1).hom b0)) =
          ((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hMk).inv.hom
            (((boundarySliceChainMap A1 R I K1).f k).hom
              ((eqToHom (congrArg (boundarySliceChains A1 R I K1).X hk)).hom
                (((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).f m1).hom b0))) := by
        intro k hk hMk; subst hk; rfl
      exact hcast m1s hm1s hM1
    have hrexc_eq : r_exc_bd =
        σ • P01 0 1 (by norm_num) ((((virtualBoundaryArrow A0 R hU).app K0).f 0).hom γ.1) +
        ((∑ s : {s : c.F.X.Strata t // s < s1 ∧ s ≠ s0 ∧
            (c.F.toFlowCategoryDiagram.stratification t).level p ≤ s},
          pushBdy SA hv R s.2.1
            (pointK (closedPt c t (s.2.1.le.trans hs1) p s.2.2.2)) K1
            (pointK_compat SA _ x1 rfl)
            ((s.1.codim : ℤ) - s1.codim) (codim_dim (A := c.subB) t s.2.1.le hs1)
            hU (1 - ((s.1.codim : ℤ) - s1.codim)) (0 + 1) (by omega) (rest s)) :
          ((virtualBd A1 R hU).obj K1).X 1) := by
      dsimp only [r_exc_bd, r_exc]
      rw [map_add, hγ_eq, hrest_eq]
    rw [hrexc_eq, hΞ0_eq, hb0_eq]
    abel
  exact ⟨b0, r_exc, Ξ0, hda0, hdb0, hW1_step1⟩

private theorem step2_loc1
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA)
    (R : Type) [CommRing R]
    (t0 t1 : S) (ht01 : t0 < t1)
    (hU : GA.UnitsAt (closedAtlas SA hv t1).lab R)
    (x1 : ↥(closedStratum SA.baseStrata t1))
    (u1 : GA.NormalProductLaws (closedAtlas SA hv t1) R)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedAtlas SA hv t1) R hU).app (pointK x1))).cycles 0)
    (bdv1 : ∀ (I : Finset ι)
        (y : GA.BoundaryRegular (closedAtlas SA hv t1) I),
        GA.Foot (closedAtlas SA hv t1).transitions ∅ I y.val.val
          ((closedAtlas SA hv t1).base x1) →
        GA.ObsLine (closedAtlas SA hv t1).lab I R →
        GA.boundaryLine (closedAtlas SA hv t1) I y.val y.property R → Prop)
    (hloc1 : IsLocalConeBdValueAt (closedAtlas SA hv t1) R hU u1 x1 W1 bdv1)
    (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t0) I)
    (p1 : GA.Foot (closedAtlas SA hv t1).transitions ∅ I
      (inclBd SA hv t0 t1 ht01 I y0).val.val
      ((closedAtlas SA hv t1).base x1))
    (hM0 : (chainIndex (chainShift (closedAtlas SA hv t0))).f
      (GA.regDim (closedAtlas SA hv t0) I - 1 +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I)) = 1)
    (w : GA.ObsLine (closedAtlas SA hv t0).lab I R)
    (c1 : GA.boundaryLine (closedAtlas SA hv t1) I
      (inclBd SA hv t0 t1 ht01 I y0).val
      (inclBd SA hv t0 t1 ht01 I y0).property R)
    (href1 : bdv1 I (inclBd SA hv t0 t1 ht01 I y0) p1 w c1)
    (v : GA.ObsLine (closedAtlas SA hv t0).lab (Finset.univ \ I) R)
    (hk1 : SA.baseStrata.dim t1 = SA.baseStrata.dim t0 + 1)
    (hm01 : (GA.regDim (closedAtlas SA hv t0) I - 1 +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I)) + 1 =
      GA.regDim (closedAtlas SA hv t0) I +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I))
    (hm1s : GA.regDim (closedAtlas SA hv t0) I +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I) =
      GA.regDim (closedAtlas SA hv t1) I - 1 +
        GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))
    (hM1 : (chainIndex (chainShift (closedAtlas SA hv t1))).f
      (GA.regDim (closedAtlas SA hv t1) I - 1 +
        GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I)) = 1) :
    ∃ (a1 : (boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).X
        (GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I)))
      (Ξ1 : ((virtualBd (closedAtlas SA hv t1) R hU).obj (pointK x1)).X 0)
      (ζ1 : (boundarySlicePair (closedAtlas SA hv t1) R I
        (inclBd SA hv t0 t1 ht01 I y0)).cycles
        (GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))),
      ((boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).d
        (GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))
        (GA.regDim (closedAtlas SA hv t0) I - 1 +
          GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I))).hom a1 = 0 ∧
      (((HA.cone ((virtualBoundaryArrow (closedAtlas SA hv t1) R hU).app
          (pointK x1))).iCycles 0).hom W1).1 =
        toBd1 SA hv t1 R hU _
          (((HA.vertexIncl (bdDiagram (closedAtlas SA hv t1) R hU (pointK x1)) I).f 1).hom
          (((boundaryChains (closedAtlas SA hv t1) R I I (pointK x1)).extendXIso
              (chainIndex (chainShift (closedAtlas SA hv t1))) hM1).inv.hom
            (((boundarySliceChainMap (closedAtlas SA hv t1) R I (pointK x1)).f _).hom a1))) +
        (((virtualBd (closedAtlas SA hv t1) R hU).obj (pointK x1)).d 0 1).hom Ξ1 ∧
      ((boundarySlicePair (closedAtlas SA hv t1) R I
        (inclBd SA hv t0 t1 ht01 I y0)).iCycles
        (GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))).hom ζ1 =
        ((evalChains (closedAtlas SA hv t1).lab Finset.univ _
            (boundarySliceChainAct (closedAtlas SA hv t1) R I (pointK x1))
            (obsCross (closedAtlas SA hv t1) R u1 I w v) ≫
          toPoint (boundarySliceSupport (closedAtlas SA hv t1) I (pointK x1))
            (inclBd SA hv t0 t1 ht01 I y0, 0)
            (boundarySlice_point_mem (closedAtlas SA hv t1) I (pointK x1)
              x1 (Set.mem_singleton _) (inclBd SA hv t0 t1 ht01 I y0) p1)).f
          (GA.regDim (closedAtlas SA hv t1) I - 1 +
            GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))).hom a1 ∧
      ((boundarySlicePair (closedAtlas SA hv t1) R I
        (inclBd SA hv t0 t1 ht01 I y0)).homologyπ
        (GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))).hom ζ1 =
        HA.pointCross R u1.leibniz
          (inclBd SA hv t0 t1 ht01 I y0)
          (0 : GA.E (closedAtlas SA hv t1).lab (Finset.univ \ I))
          (GA.regDim (closedAtlas SA hv t1) I - 1)
          (GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I)) (c1 ⊗ₜ[R] v) := by
  let A0 := closedAtlas SA hv t0
  let A1 := closedAtlas SA hv t1
  let K1 := pointK x1
  let y1 := inclBd SA hv t0 t1 ht01 I y0
  let m0 := GA.regDim A0 I - 1 + GA.dimE A0.lab (Finset.univ \ I)
  let m1s := GA.regDim A1 I - 1 + GA.dimE A1.lab (Finset.univ \ I)
  have hM0_int : SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (m0 : ℤ) = 1 := hM0
  let D_bd : Set S := {r | r < t1}
  let C1 := HA.cone ((virtualBoundaryArrow A1 R hU).app K1)
  have hW1_d1 : (((virtualBd A1 R hU).obj K1).d 1 2).hom (((C1.iCycles 0).hom W1).1) = 0 := by
    have hW1_cyc : (C1.d 0 1).hom ((C1.iCycles 0).hom W1) = 0 :=
      congrArg (fun φ => φ.hom W1) (C1.iCycles_d 0 1)
    have hC1_d : (C1.d 0 1).hom ((C1.iCycles 0).hom W1) =
        (-(((virtualBd A1 R hU).obj K1).d 1 2).hom (((C1.iCycles 0).hom W1).1),
          ((((virtualBoundaryArrow A1 R hU).app K1).f 1).hom (((C1.iCycles 0).hom W1).1) +
            (((virtualRel A1 R hU).obj K1).d 0 1).hom (((C1.iCycles 0).hom W1).2))) := by
      change ((HA.cone ((virtualBoundaryArrow A1 R hU).app K1)).d 0 (0 + 1)).hom _ = _
      rw [HA.cone_d]
      refine (HA.coneD_apply ((virtualBoundaryArrow A1 R hU).app K1) 0 _ _).trans ?_
      rw [HA.shiftSign_one, neg_one_smul]; rfl
    exact neg_eq_zero.mp (congrArg Prod.fst (hC1_d.symm.trans hW1_cyc))
  obtain ⟨zW1, hzW1⟩ := lift_cocycle ((virtualBd A1 R hU).obj K1) 1 (((C1.iCycles 0).hom W1).1) hW1_d1
  have hx1_reg : x1 ∈ A1.regularImage I := ⟨y1.val.val, y1.val.property, p1⟩
  have hdiag_eq : strataDiagram SA hv t1 R D_bd hU K1 = bdDiagram A1 R hU K1 :=
    strataDiagram_bd_eq SA hv t1 R hU K1
  have hq_v1 : HA.isQuasiIso (HA.vertexIncl (bdDiagram A1 R hU K1) I) := by
    have h := QuotQiso.strata_vertexIncl_quasiIso SA hv t1 R D_bd hU x1 I hx1_reg
    rwa [hdiag_eq] at h
  obtain ⟨cls_vert, hcls_vert⟩ := (hq_v1 1).2 ((((virtualBd A1 R hU).obj K1).homologyπ 1).hom zW1)
  let iso_ext1 := (boundaryChains A1 R I I K1).extendHomologyIso (chainIndex (chainShift A1)) hM1
  have hq_sl1 := boundarySliceChainMap_quasiIso A1 R hU I K1 m1s
  obtain ⟨cls_sl1, hcls_sl1⟩ := hq_sl1.2 (iso_ext1.hom.hom cls_vert)
  obtain ⟨za1, hza1⟩ := (ModuleCat.epi_iff_surjective
    ((boundarySliceChains A1 R I K1).homologyπ m1s)).mp inferInstance cls_sl1
  let a1 : (boundarySliceChains A1 R I K1).X m1s :=
    ((boundarySliceChains A1 R I K1).iCycles m1s).hom za1
  have hda1 : ((boundarySliceChains A1 R I K1).d m1s ((ComplexShape.down ℕ).next m1s)).hom a1 = 0 :=
    congrArg (fun φ => φ.hom za1)
      ((boundarySliceChains A1 R I K1).iCycles_d m1s ((ComplexShape.down ℕ).next m1s))
  have hda1_m0 : ((boundarySliceChains A1 R I K1).d m1s m0).hom a1 = 0 := by
    have hnext : (ComplexShape.down ℕ).next m1s = m0 :=
      ComplexShape.next_eq' (ComplexShape.down ℕ) (hm01.trans hm1s)
    rw [← hnext]; exact hda1
  let a1_bd : ((virtualBd A1 R hU).obj K1).X 1 :=
    ((HA.vertexIncl (bdDiagram A1 R hU K1) I).f 1).hom
      (((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1).inv.hom
        (((boundarySliceChainMap A1 R I K1).f m1s).hom a1))
  have hda1_bd : (((virtualBd A1 R hU).obj K1).d 1 2).hom a1_bd = 0 := by
    have hcomm1 := congrArg (fun φ => φ.hom
        (((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1).inv.hom
          (((boundarySliceChainMap A1 R I K1).f m1s).hom a1)))
      ((HA.vertexIncl (bdDiagram A1 R hU K1) I).comm 1 2)
    refine hcomm1.trans ?_
    change ((HA.vertexIncl (bdDiagram A1 R hU K1) I).f 2).hom
      ((((regradeFunctor R (chainShift A1)).obj (boundaryChains A1 R I I K1)).d 1 (1 + 1)).hom
        (((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1).inv.hom
          (((boundarySliceChainMap A1 R I K1).f m1s).hom a1))) = 0
    have hM1_next : (chainIndex (chainShift A1)).f m0 = 1 + 1 := by
      change SA.baseStrata.dim t1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (m0 : ℤ) = 2
      linarith [hM0_int, hk1]
    have h2 := extendXIso_inv_d (boundaryChains A1 R I I K1) (chainShift A1) hM1 hM1_next
      (((boundarySliceChainMap A1 R I K1).f m1s).hom a1)
    rw [h2]
    have h3 := congrArg (fun φ => φ.hom a1) ((boundarySliceChainMap A1 R I K1).comm m1s m0)
    dsimp only at h3
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h3
    rw [h3, hda1_m0, map_zero, map_zero, map_zero]
  obtain ⟨za1_bd, hza1_bd⟩ := lift_cocycle ((virtualBd A1 R hU).obj K1) 1 a1_bd hda1_bd
  have hza1_hom : (((virtualBd A1 R hU).obj K1).homologyπ 1).hom za1_bd =
      (((virtualBd A1 R hU).obj K1).homologyπ 1).hom zW1 := by
    have h1 : (((boundaryChains A1 R I I K1).extendHomologyIso (chainIndex (chainShift A1)) hM1).inv).hom
        ((HomologicalComplex.homologyMap (boundarySliceChainMap A1 R I K1) m1s).hom
          (((boundarySliceChains A1 R I K1).homologyπ m1s).hom za1)) = cls_vert := by
      rw [hza1, hcls_sl1]
      exact congrArg (fun φ => φ.hom cls_vert) iso_ext1.hom_inv_id
    rw [← hcls_vert, ← h1]
    let z_sl_ch : ((boundaryChains A1 R I I K1).cycles m1s) :=
      (HomologicalComplex.cyclesMap (boundarySliceChainMap A1 R I K1) m1s).hom za1
    let z_ext_ch : (((boundaryK A1 R I I).obj K1).cycles 1) :=
      (HomologicalComplex.extendCyclesIso (boundaryChains A1 R I I K1)
        (chainIndex (chainShift A1)) hM1).inv.hom z_sl_ch
    have hnat_v := congrArg (fun φ => φ.hom z_ext_ch)
      (HomologicalComplex.homologyπ_naturality (HA.vertexIncl (bdDiagram A1 R hU K1) I) 1)
    dsimp only at hnat_v
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hnat_v
    have hnat_sl := congrArg (fun φ => φ.hom za1)
      (HomologicalComplex.homologyπ_naturality (boundarySliceChainMap A1 R I K1) m1s)
    dsimp only at hnat_sl
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hnat_sl
    rw [hnat_sl]
    have hext_pi : (iso_ext1.inv).hom (((boundaryChains A1 R I I K1).homologyπ m1s).hom z_sl_ch) =
      (((boundaryK A1 R I I).obj K1).homologyπ 1).hom z_ext_ch := by
      have hcomm := HomologicalComplex.homologyπ_extendHomologyIso_inv (boundaryChains A1 R I I K1)
        (chainIndex (chainShift A1)) hM1
      have hcomm' := congrArg (fun φ => φ.hom z_sl_ch) hcomm
      dsimp only at hcomm'
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hcomm'
      change _ = ((HomologicalComplex.extend (boundaryChains A1 R I I K1) (chainIndex (chainShift A1))).homologyπ 1).hom z_ext_ch
      exact hcomm'
    rw [hext_pi]
    change _ = (HomologicalComplex.homologyMap (HA.vertexIncl (bdDiagram A1 R hU K1) I) 1).hom
      ((((bdDiagram A1 R hU K1).obj I I (Finset.Subset.refl I)).homologyπ 1).hom z_ext_ch)
    rw [hnat_v]
    congr 1
    apply (ModuleCat.mono_iff_injective (((virtualBd A1 R hU).obj K1).iCycles 1)).mp inferInstance
    rw [hza1_bd]
    have hc1 := congrArg (fun φ => φ.hom z_ext_ch)
      (HomologicalComplex.cyclesMap_i (HA.vertexIncl (bdDiagram A1 R hU K1) I) 1)
    dsimp only at hc1
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hc1
    refine Eq.trans ?_ hc1.symm
    dsimp only [a1_bd]
    congr 1
    have hc2 := congrArg (fun φ => φ.hom z_sl_ch)
      (HomologicalComplex.extendCyclesIso_inv_iCycles (boundaryChains A1 R I I K1)
        (chainIndex (chainShift A1)) hM1)
    dsimp only at hc2
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hc2
    refine Eq.trans ?_ hc2.symm
    congr 1
    have hc3 := congrArg (fun φ => φ.hom za1)
      (HomologicalComplex.cyclesMap_i (boundarySliceChainMap A1 R I K1) m1s)
    dsimp only at hc3
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hc3
    exact hc3.symm
  have hdiff1 : (((virtualBd A1 R hU).obj K1).homologyπ 1).hom (zW1 - za1_bd) = 0 := by
    rw [map_sub, hza1_hom, sub_self]
  rw [cocycle_homologyπ_eq_zero] at hdiff1
  obtain ⟨Ξ1, hΞ1⟩ := hdiff1
  change ((virtualBd A1 R hU).obj K1).X 0 at Ξ1
  have hW1_a1 : (((C1.iCycles 0).hom W1).1) =
      a1_bd + (((virtualBd A1 R hU).obj K1).d 0 1).hom Ξ1 := by
    rw [map_sub, hzW1, hza1_bd] at hΞ1
    exact eq_add_of_sub_eq' hΞ1.symm
  let ξ1 : C1.X (0 - 1) := (Ξ1, 0)
  let W1' : C1.cycles 0 := W1 + (C1.toCycles (0 - 1) 0).hom ξ1
  have hW1'_hom : (C1.homologyπ 0).hom W1 = (C1.homologyπ 0).hom W1' := by
    have hz : (C1.homologyπ 0).hom ((C1.toCycles (0 - 1) 0).hom ξ1) = 0 :=
      ConcreteCategory.congr_hom (C1.toCycles_comp_homologyπ (0 - 1) 0) ξ1
    change _ = (C1.homologyπ 0).hom (W1 + (C1.toCycles (0 - 1) 0).hom ξ1)
    rw [map_add, hz, add_zero]
  have hW1'_fst : ((C1.iCycles 0).hom W1').1 = a1_bd := by
    have h1 : (C1.iCycles 0).hom W1' = (C1.iCycles 0).hom W1 + (C1.d (0 - 1) 0).hom ξ1 := by
      change (C1.iCycles 0).hom (W1 + (C1.toCycles (0 - 1) 0).hom ξ1) = _
      rw [map_add]; congr 1
      exact ConcreteCategory.congr_hom (C1.toCycles_i (0 - 1) 0) ξ1
    have hd_ξ1 : ((C1.d (0 - 1) 0).hom ξ1).1 =
        -(((virtualBd A1 R hU).obj K1).d 0 1).hom Ξ1 := by
      change (((HA.cone ((virtualBoundaryArrow A1 R hU).app K1)).d (0 - 1) 0).hom (Ξ1, 0)).1 = _
      have haux : ∀ (m : ℤ) (hm : (0 - 1 : ℤ) + 1 = m)
          (x : ((virtualBd A1 R hU).obj K1).X ((0 - 1 : ℤ) + 1)),
          (((HA.cone ((virtualBoundaryArrow A1 R hU).app K1)).d (0 - 1) m).hom
            (x, (0 : ((virtualRel A1 R hU).obj K1).X (0 - 1)))).1 =
          -(((virtualBd A1 R hU).obj K1).d ((0 - 1 : ℤ) + 1) (m + 1)).hom x := by
        intro m hm x; subst hm
        rw [HA.cone_d]
        refine (congrArg Prod.fst (HA.coneD_apply ((virtualBoundaryArrow A1 R hU).app K1) (0 - 1) x 0)).trans ?_
        rw [HA.shiftSign_one, neg_one_smul]
      exact haux 0 (by norm_num) Ξ1
    rw [h1, Prod.fst_add, hW1_a1, hd_ξ1]
    abel
  let ω : GA.ObsLine SA.atlas.lab Finset.univ R := obsCross A1 R u1 I w v
  let ev1 := evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω ≫
    toPoint (boundarySliceSupport A1 I K1) (y1, 0)
      (boundarySlice_point_mem A1 I K1 x1 (Set.mem_singleton x1) y1 p1)
  have hd_ev1 : ((boundarySlicePair A1 R I y1).d m1s ((ComplexShape.down ℕ).next m1s)).hom
      ((ev1.f m1s).hom a1) = 0 := by
    have hcomm := congrArg (fun φ => φ.hom a1) (ev1.comm m1s ((ComplexShape.down ℕ).next m1s))
    dsimp only at hcomm
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hcomm
    rw [hcomm]
    change (ev1.f _).hom (((boundarySliceChains A1 R I K1).d m1s _).hom a1) = 0
    rw [hda1, map_zero]
  obtain ⟨ζ1, hζ1⟩ := lift_cycle_nat (boundarySlicePair A1 R I y1) m1s ((ev1.f m1s).hom a1) hd_ev1
  have hζ1_val := hloc1 I y1 p1 hM1 a1 W1' hW1'_fst hW1'_hom w c1 href1 v ζ1 hζ1
  exact ⟨a1, Ξ1, ζ1, hda1_m0, hW1_a1, hζ1, hζ1_val⟩

private theorem step3_descent
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA)
    (R : Type) [CommRing R]
    (t0 t1 : S) (ht01 : t0 < t1)
    (hU : GA.UnitsAt (closedAtlas SA hv t1).lab R)
    (x0 : ↥(closedStratum SA.baseStrata t0))
    (x1 : ↥(closedStratum SA.baseStrata t1))
    (hK01 : ∀ z ∈ (pointK x1).1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ (pointK x0).1)
    (σ : R) (hσ : σ * σ = 1)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedAtlas SA hv t1) R hU).app (pointK x1))).cycles 0)
    (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t0) I)
    (p1 : GA.Foot (closedAtlas SA hv t1).transitions ∅ I
      (inclBd SA hv t0 t1 ht01 I y0).val.val
      ((closedAtlas SA hv t1).base x1))
    (hM0 : (chainIndex (chainShift (closedAtlas SA hv t0))).f
      (GA.regDim (closedAtlas SA hv t0) I - 1 +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I)) = 1)
    (a0 : (boundarySliceChains (closedAtlas SA hv t0) R I (pointK x0)).X
      (GA.regDim (closedAtlas SA hv t0) I - 1 +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I)))
    (hk1 : SA.baseStrata.dim t1 = SA.baseStrata.dim t0 + 1)
    (hm01 : (GA.regDim (closedAtlas SA hv t0) I - 1 +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I)) + 1 =
      GA.regDim (closedAtlas SA hv t0) I +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I))
    (hm1s : GA.regDim (closedAtlas SA hv t0) I +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I) =
      GA.regDim (closedAtlas SA hv t1) I - 1 +
        GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))
    (hM1 : (chainIndex (chainShift (closedAtlas SA hv t1))).f
      (GA.regDim (closedAtlas SA hv t1) I - 1 +
        GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I)) = 1)
    (b0 : (sliceChains (closedAtlas SA hv t0) R I (pointK x0)).X
      (GA.regDim (closedAtlas SA hv t0) I +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I)))
    (r_exc : (HA.totalDiagram (strataDiagram SA hv t1 R
      {r : S | r < t1 ∧ r ≠ t0} hU (pointK x1))).X 1)
    (Ξ0 : ((virtualBd (closedAtlas SA hv t1) R hU).obj (pointK x1)).X 0)
    (hdb0 : ((sliceChains (closedAtlas SA hv t0) R I (pointK x0)).d
      (GA.regDim (closedAtlas SA hv t0) I +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I))
      (GA.regDim (closedAtlas SA hv t0) I - 1 +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I))).hom b0 =
      -(((boundarySliceInclChains (closedAtlas SA hv t0) R I (pointK x0)).f
        (GA.regDim (closedAtlas SA hv t0) I - 1 +
          GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I))).hom a0))
    (hW1_step1 : (((HA.cone ((virtualBoundaryArrow (closedAtlas SA hv t1) R hU).app
        (pointK x1))).iCycles 0).hom W1).1 =
      (σ • toBd1 SA hv t1 R hU _
        (((HA.vertexIncl (bdDiagram (closedAtlas SA hv t1) R hU (pointK x1)) I).f 1).hom
        (((boundaryChains (closedAtlas SA hv t1) R I I (pointK x1)).extendXIso
            (chainIndex (chainShift (closedAtlas SA hv t1))) hM1).inv.hom
          (((boundarySliceChainMap (closedAtlas SA hv t1) R I (pointK x1)).f _).hom
            ((eqToHom (congrArg (boundarySliceChains (closedAtlas SA hv t1) R I
                (pointK x1)).X hm1s)).hom
              (((StepFinal.kappaCh SA hv R ht01 (pointK x0) (pointK x1) hK01 I).f _).hom b0)))))) +
      toBd1 SA hv t1 R hU _
        (((HA.totalMap (strataDiagramIncl SA hv t1 R
          (show {r : S | r < t1 ∧ r ≠ t0} ⊆ {r : S | r < t1} from fun _ h => h.1)
          hU (pointK x1))).f 1).hom r_exc) +
      (((virtualBd (closedAtlas SA hv t1) R hU).obj (pointK x1)).d 0 1).hom Ξ0)
    (a1 : (boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).X
      (GA.regDim (closedAtlas SA hv t1) I - 1 +
        GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I)))
    (Ξ1 : ((virtualBd (closedAtlas SA hv t1) R hU).obj (pointK x1)).X 0)
    (hda1_m0 : ((boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).d
      (GA.regDim (closedAtlas SA hv t1) I - 1 +
        GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))
      (GA.regDim (closedAtlas SA hv t0) I - 1 +
        GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I))).hom a1 = 0)
    (hW1_a1 : (((HA.cone ((virtualBoundaryArrow (closedAtlas SA hv t1) R hU).app
        (pointK x1))).iCycles 0).hom W1).1 =
      toBd1 SA hv t1 R hU _
        (((HA.vertexIncl (bdDiagram (closedAtlas SA hv t1) R hU (pointK x1)) I).f 1).hom
        (((boundaryChains (closedAtlas SA hv t1) R I I (pointK x1)).extendXIso
            (chainIndex (chainShift (closedAtlas SA hv t1))) hM1).inv.hom
          (((boundarySliceChainMap (closedAtlas SA hv t1) R I (pointK x1)).f _).hom a1))) +
      (((virtualBd (closedAtlas SA hv t1) R hU).obj (pointK x1)).d 0 1).hom Ξ1) :
    ∃ (r_sl : (strataSliceChains SA hv t1 R {r : S | r < t1 ∧ r ≠ t0} I (pointK x1)).X
        (GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I)))
      (ξ_sl : (boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).X
        ((GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I)) + 1)),
      σ • a1 -
        (eqToHom (congrArg (boundarySliceChains (closedAtlas SA hv t1) R I
          (pointK x1)).X hm1s)).hom
          (((StepFinal.kappaCh SA hv R ht01 (pointK x0) (pointK x1) hK01 I).f
            (GA.regDim (closedAtlas SA hv t0) I +
              GA.dimE (closedAtlas SA hv t0).lab (Finset.univ \ I))).hom b0) =
      ((strataSliceIncl SA hv t1 R {r : S | r < t1 ∧ r ≠ t0} I (pointK x1)).f
        (GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))).hom r_sl +
      ((boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).d
        ((GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I)) + 1)
        (GA.regDim (closedAtlas SA hv t1) I - 1 +
          GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I))).hom ξ_sl := by
  let A0 := closedAtlas SA hv t0
  let A1 := closedAtlas SA hv t1
  let K0 := pointK x0
  let K1 := pointK x1
  let y1 := inclBd SA hv t0 t1 ht01 I y0
  let m0 := GA.regDim A0 I - 1 + GA.dimE A0.lab (Finset.univ \ I)
  let m1 := GA.regDim A0 I + GA.dimE A0.lab (Finset.univ \ I)
  let m1s := GA.regDim A1 I - 1 + GA.dimE A1.lab (Finset.univ \ I)
  have hM0_int : SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (m0 : ℤ) = 1 := hM0
  let D_bd : Set S := {r | r < t1}
  let D_exc : Set S := {r | r < t1 ∧ r ≠ t0}
  have hD_sub : D_exc ⊆ D_bd := fun _ h => h.1
  have hD_lt0 : ∀ r : S, r < t0 → r ∈ D_exc :=
    fun r hr => ⟨lt_trans hr ht01, ne_of_lt hr⟩
  have hx1_reg : x1 ∈ A1.regularImage I := ⟨y1.val.val, y1.val.property, p1⟩
  let r_exc_bd : ((virtualBd A1 R hU).obj K1).X 1 :=
    ((HA.totalMap (strataDiagramIncl SA hv t1 R hD_sub hU K1)).f 1).hom r_exc
  let b0_k : (boundarySliceChains A1 R I K1).X m1s :=
    (eqToHom (congrArg (boundarySliceChains A1 R I K1).X hm1s)).hom
      (((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).f m1).hom b0)
  let b0_bd : ((virtualBd A1 R hU).obj K1).X 1 :=
    ((HA.vertexIncl (bdDiagram A1 R hU K1) I).f 1).hom
      (((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1).inv.hom
        (((boundarySliceChainMap A1 R I K1).f m1s).hom b0_k))
  let a1_bd : ((virtualBd A1 R hU).obj K1).X 1 :=
    ((HA.vertexIncl (bdDiagram A1 R hU K1) I).f 1).hom
      (((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1).inv.hom
        (((boundarySliceChainMap A1 R I K1).f m1s).hom a1))
  let a1_sc : (boundarySliceChains A1 R I K1).X m1s := σ • a1
  let x_sl : (boundarySliceChains A1 R I K1).X m1s := a1_sc - b0_k
  let x_I : ((boundaryK A1 R I I).obj K1).X 1 :=
    ((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1).inv.hom
      (((boundarySliceChainMap A1 R I K1).f m1s).hom x_sl)
  have hx_I_eq : toBd1 SA hv t1 R hU K1
        (((HA.vertexIncl (strataDiagram SA hv t1 R D_bd hU K1) I).f 1).hom x_I) =
      toBd1 SA hv t1 R hU K1
        (((HA.totalMap (strataDiagramIncl SA hv t1 R hD_sub hU K1)).f 1).hom (σ • r_exc)) +
      (((virtualBd A1 R hU).obj K1).d 0 1).hom (σ • (Ξ0 - Ξ1)) := by
    have h1 := hW1_a1.symm.trans hW1_step1
    have h2 : σ • a1_bd =
        b0_bd +
        σ • r_exc_bd +
        (((virtualBd A1 R hU).obj K1).d 0 1).hom (σ • (Ξ0 - Ξ1)) := by
      have h3 := congrArg (fun z => σ • z) (eq_sub_of_add_eq h1)
      simp only [smul_add, smul_sub, smul_smul, hσ, one_smul, map_smul, map_sub] at h3 ⊢
      calc σ • a1_bd
          = b0_bd +
            σ • r_exc_bd +
            σ • (((virtualBd A1 R hU).obj K1).d 0 1).hom Ξ0 -
            σ • (((virtualBd A1 R hU).obj K1).d 0 1).hom Ξ1 := h3
        _ = _ := by abel
    have h4 : toBd1 SA hv t1 R hU K1
          (((HA.vertexIncl (strataDiagram SA hv t1 R D_bd hU K1) I).f 1).hom x_I) =
        σ • a1_bd - b0_bd := by
      rw [strataBd_vertexIncl_apply SA hv t1 R hU K1 I x_I]
      dsimp only [x_I, x_sl, a1_sc, a1_bd, b0_bd]
      rw [map_sub, map_sub, map_sub, map_smul, map_smul, map_smul]
    have hrexc_smul : σ • r_exc_bd =
        toBd1 SA hv t1 R hU K1
          (((HA.totalMap (strataDiagramIncl SA hv t1 R hD_sub hU K1)).f 1).hom (σ • r_exc)) :=
      (map_smul _ σ r_exc).symm
    rw [h4, h2, hrexc_smul]; abel_nf
  let u_sl : (strataSliceChains SA hv t1 R D_exc I K1).X m0 :=
    ((pushBdSliceToStrata SA hv R D_exc hD_lt0 K0 K1 ht01 hK01 I).f m0).hom a0
  have hdx_sl : ((boundarySliceChains A1 R I K1).d m1s m0).hom x_sl =
      ((strataSliceIncl SA hv t1 R D_exc I K1).f m0).hom u_sl := by
    dsimp only [x_sl, a1_sc, b0_k]
    rw [map_sub, map_smul, hda1_m0, smul_zero, zero_sub]
    have hcast : ∀ (k : ℕ) (hk : m1 = k),
        ((boundarySliceChains A1 R I K1).d k m0).hom
          ((eqToHom (congrArg (boundarySliceChains A1 R I K1).X hk)).hom
            (((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).f m1).hom b0)) =
        ((boundarySliceChains A1 R I K1).d m1 m0).hom
          (((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).f m1).hom b0) := by
      intro k hk; subst hk; rfl
    rw [hcast m1s hm1s]
    have hcomm := congrArg (fun φ => φ.hom b0)
      ((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).comm m1 m0)
    dsimp only at hcomm
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hcomm
    rw [hcomm, hdb0, map_neg, neg_neg]
    apply VA.fixedVal_injective R A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) m0
    have hraw : boundarySliceInclRaw A0 R I K0 ≫ StepFinal.kappaRaw SA hv R ht01 K0 K1 hK01 I =
        pushBdSliceToStrataRaw SA hv R D_exc hD_lt0 K0 K1 ht01 hK01 I ≫
        strataSliceRawIncl SA hv t1 R D_exc I K1 := by
      unfold pushBdSliceToStrataRaw strataSliceRawIncl boundarySliceInclRaw StepFinal.kappaRaw
      rw [HA.pairMap_comp, HA.pairMap_comp]
      rfl
    have hL : VA.fixedVal R A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) m0
        (((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).f m0).hom
          (((boundarySliceInclChains A0 R I K0).f m0).hom a0)) =
        TensorProduct.map ((boundarySliceInclRaw A0 R I K0 ≫ StepFinal.kappaRaw SA hv R ht01 K0 K1 hK01 I).f m0).hom
          (LinearMap.id (M := Module.Dual R (GA.ObsLine A1.lab Finset.univ R)))
          (VA.fixedVal R A0.lab Finset.univ _ (boundarySliceChainAct A0 R I K0) m0 a0) := by
      change TensorProduct.map ((StepFinal.kappaRaw SA hv R ht01 K0 K1 hK01 I).f m0).hom LinearMap.id
          (TensorProduct.map ((boundarySliceInclRaw A0 R I K0).f m0).hom LinearMap.id _) = _
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]; rfl
    have hR : VA.fixedVal R A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) m0
        (((strataSliceIncl SA hv t1 R D_exc I K1).f m0).hom u_sl) =
        TensorProduct.map ((pushBdSliceToStrataRaw SA hv R D_exc hD_lt0 K0 K1 ht01 hK01 I ≫
          strataSliceRawIncl SA hv t1 R D_exc I K1).f m0).hom
          (LinearMap.id (M := Module.Dual R (GA.ObsLine A1.lab Finset.univ R)))
          (VA.fixedVal R A0.lab Finset.univ _ (boundarySliceChainAct A0 R I K0) m0 a0) := by
      change TensorProduct.map ((strataSliceRawIncl SA hv t1 R D_exc I K1).f m0).hom LinearMap.id
          (TensorProduct.map ((pushBdSliceToStrataRaw SA hv R D_exc hD_lt0 K0 K1 ht01 hK01 I).f m0).hom LinearMap.id _) = _
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]; rfl
    rw [hL, hR, hraw]
  have hM1_2 : (chainIndex (chainShift A1)).f m0 = 1 + 1 := by
    change SA.baseStrata.dim t1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (m0 : ℤ) = 2
    linarith [hM0_int, hk1]
  let u_I : ((strataDiagram SA hv t1 R D_exc hU K1).obj I I le_rfl).X (1 + 1) :=
    ((strataChains SA hv t1 R D_exc I I K1).extendXIso (chainIndex (chainShift A1)) hM1_2).inv.hom
      (((strataSliceChainMap SA hv t1 R D_exc I K1).f m0).hom u_sl)
  have hsq2 := strataSliceChainMap_comm_toBd SA hv R D_exc hD_sub I K1
  have hdx_I : (((strataDiagram SA hv t1 R D_bd hU K1).obj I I le_rfl).d 1 (1 + 1)).hom x_I =
      (((strataDiagramIncl SA hv t1 R hD_sub hU K1).app I I le_rfl).f (1 + 1)).hom u_I := by
    have h1 := strataBd_extendXIso_inv_d SA hv t1 R hU K1 I hM1 hM1_2
      (((boundarySliceChainMap A1 R I K1).f m1s).hom x_sl)
    refine h1.trans ?_
    have h2 := congrArg (fun φ => φ.hom x_sl) ((boundarySliceChainMap A1 R I K1).comm m1s m0)
    dsimp only at h2
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h2
    rw [h2, hdx_sl]
    have h3 := congrArg (fun φ => (φ.f m0).hom u_sl) hsq2
    dsimp only at h3
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at h3
    rw [← h3]
    exact (strataBd_extendXIso_inv_map SA hv t1 R D_exc hD_sub hU K1 I hM1_2
      (((strataSliceChainMap SA hv t1 R D_exc I K1).f m0).hom u_sl)).symm
  obtain ⟨r_I, ξ_I, hx_I_desc⟩ := square_descent_cochain
    ((strataDiagramIncl SA hv t1 R hD_sub hU K1).app I I le_rfl)
    (HA.totalMap (strataDiagramIncl SA hv t1 R hD_sub hU K1))
    (HA.vertexIncl (strataDiagram SA hv t1 R D_exc hU K1) I)
    (HA.vertexIncl (strataDiagram SA hv t1 R D_bd hU K1) I)
    (ChainHelpers.vertexIncl_totalMap (strataDiagramIncl SA hv t1 R hD_sub hU K1) I)
    (QuotQiso.strata_vertexIncl_quasiIso SA hv t1 R D_exc hU x1 I hx1_reg)
    (QuotQiso.strata_vertexIncl_quasiIso SA hv t1 R D_bd hU x1 I hx1_reg)
    (strataDiagramIncl_injective SA hv t1 R hD_sub hU K1 I I (Finset.Subset.refl I))
    (totalMap_strataDiagramIncl_injective SA hv t1 R hD_sub hU K1)
    x_I (σ • r_exc) (σ • (Ξ0 - Ξ1)) hx_I_eq u_I hdx_I
  have hM1_0 : (chainIndex (chainShift A1)).f (m0 + 1 + 1) = 1 - 1 := by
    change SA.baseStrata.dim t1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - ((m0 + 1 + 1 : ℕ) : ℤ) = 0
    push_cast; linarith [hM0_int, hk1]
  have hm1s_succ : m1s = m0 + 1 := (hm01.trans hm1s).symm
  let j_ch := strataToBdChain SA hv R D_exc hD_sub I K1
  have hj_ch_inj := strataToBdChain_injective SA hv R D_exc hD_sub hU I K1
  have hM1_m01 : (chainIndex (chainShift A1)).f (m0 + 1) = 1 := by rw [← hm1s_succ]; exact hM1
  let x_sl' : (boundarySliceChains A1 R I K1).X (m0 + 1) :=
    (eqToHom (congrArg (boundarySliceChains A1 R I K1).X hm1s_succ)).hom x_sl
  let y_ch : (strataChains SA hv t1 R D_exc I I K1).X (m0 + 1) :=
    ((strataChains SA hv t1 R D_exc I I K1).extendXIso (chainIndex (chainShift A1)) hM1_m01).hom.hom r_I
  let Ξ_ch : (boundaryChains A1 R I I K1).X (m0 + 1 + 1) :=
    ((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1_0).hom.hom ξ_I
  have hx_ch_eq : ((boundarySliceChainMap A1 R I K1).f (m0 + 1)).hom x_sl' =
      (j_ch.f (m0 + 1)).hom y_ch + ((boundaryChains A1 R I I K1).d (m0 + 1 + 1) (m0 + 1)).hom Ξ_ch := by
    have hinj := (ModuleCat.mono_iff_injective
      (((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1_m01).inv)).mp inferInstance
    apply hinj
    rw [map_add]
    have hL : ((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1_m01).inv.hom
        (((boundarySliceChainMap A1 R I K1).f (m0 + 1)).hom x_sl') = x_I := by
      have aux : ∀ (k : ℕ) (hk : m1s = k) (hMk : (chainIndex (chainShift A1)).f k = 1),
          ((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hMk).inv.hom
            (((boundarySliceChainMap A1 R I K1).f k).hom
              ((eqToHom (congrArg (boundarySliceChains A1 R I K1).X hk)).hom x_sl)) = x_I := by
        intro k hk hMk; subst hk; rfl
      exact aux (m0 + 1) hm1s_succ hM1_m01
    have hR1 : ((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1_m01).inv.hom
        ((j_ch.f (m0 + 1)).hom y_ch) =
        (((strataDiagramIncl SA hv t1 R hD_sub hU K1).app I I le_rfl).f 1).hom r_I := by
      rw [← strataBd_extendXIso_inv_map SA hv t1 R D_exc hD_sub hU K1 I hM1_m01 y_ch]
      congr 1
      exact congrArg (fun φ => φ.hom r_I)
        ((strataChains SA hv t1 R D_exc I I K1).extendXIso (chainIndex (chainShift A1)) hM1_m01).hom_inv_id
    have hR2 : ((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1_m01).inv.hom
        (((boundaryChains A1 R I I K1).d (m0 + 1 + 1) (m0 + 1)).hom Ξ_ch) =
        (((strataDiagram SA hv t1 R D_bd hU K1).obj I I le_rfl).d (1 - 1) 1).hom ξ_I := by
      have hM1_m01' : (chainIndex (chainShift A1)).f (m0 + 1) = (1 - 1) + 1 := by
        simpa using hM1_m01
      have hd := strataBd_extendXIso_inv_d SA hv t1 R hU K1 I hM1_0 hM1_m01' Ξ_ch
      have hinv : ((boundaryChains (closedAtlas SA hv t1) R I I K1).extendXIso
          (chainIndex (chainShift (closedAtlas SA hv t1))) hM1_0).inv.hom Ξ_ch = ξ_I :=
        congrArg (fun φ => φ.hom ξ_I)
          ((boundaryChains A1 R I I K1).extendXIso (chainIndex (chainShift A1)) hM1_0).hom_inv_id
      rw [hinv] at hd
      exact hd.symm
    rw [hL, hR1, hR2]
    exact hx_I_desc
  have hdx_sl' : ((boundarySliceChains A1 R I K1).d (m0 + 1) m0).hom x_sl' =
      ((strataSliceIncl SA hv t1 R D_exc I K1).f m0).hom u_sl := by
    have aux : ∀ (k : ℕ) (hk : m1s = k),
        ((boundarySliceChains A1 R I K1).d k m0).hom
          ((eqToHom (congrArg (boundarySliceChains A1 R I K1).X hk)).hom x_sl) =
        ((boundarySliceChains A1 R I K1).d m1s m0).hom x_sl := by
      intro k hk; subst hk; rfl
    exact (aux (m0 + 1) hm1s_succ).trans hdx_sl
  obtain ⟨r_sl', ξ_sl', hx_sl_desc⟩ := square_descent_chain
    (strataSliceIncl SA hv t1 R D_exc I K1) j_ch
    (strataSliceChainMap SA hv t1 R D_exc I K1) (boundarySliceChainMap A1 R I K1)
    hsq2
    (strataSliceChainMap_quasiIso SA hv t1 R D_exc hD_sub hU I x1)
    (boundarySliceChainMap_quasiIso A1 R hU I K1)
    (strataSliceIncl_injective SA hv t1 R D_exc I hU K1)
    hj_ch_inj
    x_sl' y_ch Ξ_ch hx_ch_eq u_sl hdx_sl'
  let r_sl : (strataSliceChains SA hv t1 R D_exc I K1).X m1s :=
    (eqToHom (congrArg (strataSliceChains SA hv t1 R D_exc I K1).X hm1s_succ.symm)).hom r_sl'
  let ξ_sl : (boundarySliceChains A1 R I K1).X (m1s + 1) :=
    (eqToHom (congrArg (boundarySliceChains A1 R I K1).X (congrArg (· + 1) hm1s_succ.symm))).hom ξ_sl'
  have hx_sl_eq : x_sl =
      ((strataSliceIncl SA hv t1 R D_exc I K1).f m1s).hom r_sl +
      ((boundarySliceChains A1 R I K1).d (m1s + 1) m1s).hom ξ_sl := by
    have aux : ∀ (k : ℕ) (hk : m1s = k)
        (r' : (strataSliceChains SA hv t1 R D_exc I K1).X k)
        (ξ' : (boundarySliceChains A1 R I K1).X (k + 1)),
        (eqToHom (congrArg (boundarySliceChains A1 R I K1).X hk)).hom x_sl =
          ((strataSliceIncl SA hv t1 R D_exc I K1).f k).hom r' +
          ((boundarySliceChains A1 R I K1).d (k + 1) k).hom ξ' →
        x_sl =
          ((strataSliceIncl SA hv t1 R D_exc I K1).f m1s).hom
            ((eqToHom (congrArg (strataSliceChains SA hv t1 R D_exc I K1).X hk.symm)).hom r') +
          ((boundarySliceChains A1 R I K1).d (m1s + 1) m1s).hom
            ((eqToHom (congrArg (boundarySliceChains A1 R I K1).X (congrArg (· + 1) hk.symm))).hom ξ') := by
      intro k hk r' ξ' h; subst hk; exact h
    exact aux (m0 + 1) hm1s_succ r_sl' ξ_sl' hx_sl_desc
  exact ⟨r_sl, ξ_sl, hx_sl_eq⟩

theorem proved
    (c : GeomContext) (t : FlowTriple c.P) (s0 s1 u : c.F.X.Strata t)
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (p : c.F.X.obj t)
    (hx_lt : (c.F.toFlowCategoryDiagram.stratification t).level p < s0)
    (u1 : GA.NormalProductLaws (closedA c.data t hs1) c.R)
    (u0 : GA.NormalProductLaws (closedA c.data t hs0) c.R)
    (σ : c.R) (hσ : σ * σ = 1)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))).cycles 0)
    (W0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).cycles 0)
    (hdecomp : HasCornerBdDecomp c t hlt hcodim hs1 hs0 p hx_lt.le σ W1 W0)
    (bdv1 : ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
        (y : GA.BoundaryRegular (closedA c.data t hs1) I),
        GA.Foot (closedA c.data t hs1).transitions ∅ I y.val.val
          ((closedA c.data t hs1).base (closedPt c t hs1 p (hx_lt.le.trans hlt.le))) →
        GA.ObsLine (closedA c.data t hs1).lab I c.R →
        GA.boundaryLine (closedA c.data t hs1) I y.val y.property c.R → Prop)
    (hloc1 : IsLocalConeBdValueAt (closedA c.data t hs1) c.R (c.data.units t u) u1
      (closedPt c t hs1 p (hx_lt.le.trans hlt.le)) W1 bdv1)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
    (y0 : GA.BoundaryRegular (closedA c.data t hs0) I)
    (p0 : GA.Foot (closedA c.data t hs0).transitions ∅ I y0.val.val
      ((closedA c.data t hs0).base (closedPt c t hs0 p hx_lt.le)))
    (p1 : GA.Foot (closedA c.data t hs1).transitions ∅ I
      (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).val.val
      ((closedA c.data t hs1).base (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))
    (hM0 : (chainIndex (chainShift (closedA c.data t hs0))).f
      (GA.regDim (closedA c.data t hs0) I - 1 +
        GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)) = 1)
    (a0 : (boundarySliceChains (closedA c.data t hs0) c.R I
      (pointK (closedPt c t hs0 p hx_lt.le))).X
      (GA.regDim (closedA c.data t hs0) I - 1 +
        GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)))
    (W0' : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).cycles 0)
    (hW0'_fst : (((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
        (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).iCycles 0).hom
        W0').1 =
      ((HA.vertexIncl (bdDiagram (closedA c.data t hs0) c.R (c.data.units t u)
          (pointK (closedPt c t hs0 p hx_lt.le))) I).f (0 + 1)).hom
        (((boundaryChains (closedA c.data t hs0) c.R I I
            (pointK (closedPt c t hs0 p hx_lt.le))).extendXIso
            (chainIndex (chainShift (closedA c.data t hs0))) hM0).inv.hom
          (((boundarySliceChainMap (closedA c.data t hs0) c.R I
            (pointK (closedPt c t hs0 p hx_lt.le))).f _).hom a0)))
    (hW0_hom : ((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
        (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).homologyπ 0).hom W0 =
      ((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
        (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).homologyπ 0).hom W0')
    (w : GA.ObsLine (closedA c.data t hs0).lab I c.R)
    (c1 : GA.boundaryLine (closedA c.data t hs1) I
      (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).val
      (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).property
      c.R)
    (href1 : bdv1 I (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0)
      p1 w c1)
    (v : GA.ObsLine (closedA c.data t hs0).lab (Finset.univ \ I) c.R)
    (ζ0 : (boundarySlicePair (closedA c.data t hs0) c.R I y0).cycles
      (GA.regDim (closedA c.data t hs0) I - 1 +
        GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)))
    (hζ0 : ((boundarySlicePair (closedA c.data t hs0) c.R I y0).iCycles
        (GA.regDim (closedA c.data t hs0) I - 1 +
          GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom ζ0 =
      ((evalChains (closedA c.data t hs0).lab Finset.univ _
          (boundarySliceChainAct (closedA c.data t hs0) c.R I
            (pointK (closedPt c t hs0 p hx_lt.le)))
          (obsCross (closedA c.data t hs0) c.R u0 I w v) ≫
        toPoint (boundarySliceSupport (closedA c.data t hs0) I
            (pointK (closedPt c t hs0 p hx_lt.le))) (y0, 0)
          (boundarySlice_point_mem (closedA c.data t hs0) I
            (pointK (closedPt c t hs0 p hx_lt.le))
            (closedPt c t hs0 p hx_lt.le) (Set.mem_singleton _) y0 p0)).f
          (GA.regDim (closedA c.data t hs0) I - 1 +
            GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom a0) :
    Orient.CornerReliefMatch (c.subB.atlas t u) (c.data.valid t u) c.R
      ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0
      (Orient.orientCross (closedA c.data t hs1) rfl c.R u1 I
        (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0) (σ • c1) v)
      (((boundarySlicePair (closedA c.data t hs0) c.R I y0).homologyπ
        (GA.regDim (closedA c.data t hs0) I - 1 +
          GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom ζ0) := by
  let SA := c.subB.atlas t u
  let hv := c.data.valid t u
  let t0 : CornerStrata c.F.toFlowCategoryDiagram t u := ⟨s0, hs0⟩
  let t1 : CornerStrata c.F.toFlowCategoryDiagram t u := ⟨s1, hs1⟩
  have ht01 : t0 < t1 := hlt
  let A0 := closedAtlas SA hv t0
  let A1 := closedAtlas SA hv t1
  let y1 := inclBd SA hv t0 t1 ht01 I y0
  have hk1 : SA.baseStrata.dim t1 = SA.baseStrata.dim t0 + 1 := by
    have := codim_dim (A := c.subB) t hlt.le hs1
    dsimp only [SA, t0, t1]
    omega
  let m0 := GA.regDim A0 I - 1 + GA.dimE A0.lab (Finset.univ \ I)
  let m1 := GA.regDim A0 I + GA.dimE A0.lab (Finset.univ \ I)
  let m1s := GA.regDim A1 I - 1 + GA.dimE A1.lab (Finset.univ \ I)
  have hreg0_pos : 1 ≤ SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab I : ℤ) :=
    (A0.regular_dimension I y0.val.val y0.val.property).2 y0.property
  have hreg0 : (GA.regDim A0 I : ℤ) = SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab I : ℤ) := by
    unfold GA.regDim
    change ((SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab I : ℤ)).toNat : ℤ) = _
    omega
  have hreg1_pos : 1 ≤ SA.baseStrata.dim t1 + (GA.dimE SA.atlas.lab I : ℤ) :=
    (A1.regular_dimension I y1.val.val y1.val.property).2 y1.property
  have hreg1 : (GA.regDim A1 I : ℤ) = SA.baseStrata.dim t1 + (GA.dimE SA.atlas.lab I : ℤ) := by
    unfold GA.regDim
    change ((SA.baseStrata.dim t1 + (GA.dimE SA.atlas.lab I : ℤ)).toNat : ℤ) = _
    omega
  have hM0_int : SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (m0 : ℤ) = 1 := hM0
  have hm01 : m0 + 1 = m1 := by
    change (GA.regDim A0 I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) + 1 =
      GA.regDim A0 I + GA.dimE SA.atlas.lab (Finset.univ \ I)
    omega
  have hm1s : m1 = m1s := by
    change GA.regDim A0 I + GA.dimE SA.atlas.lab (Finset.univ \ I) =
      GA.regDim A1 I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)
    omega
  have hN0 : (chainIndex (chainShift A0)).f m1 = 0 := by
    change SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (m1 : ℤ) = 0
    omega
  have hM1 : (chainIndex (chainShift A1)).f m1s = 1 := by
    change SA.baseStrata.dim t1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (m1s : ℤ) = 1
    omega
  obtain ⟨b0, r_exc, Ξ0, hda0, hdb0, hW1_step1⟩ :=
    step1_decomp c t s0 s1 u hlt hcodim hs1 hs0 p hx_lt σ W1 W0 hdecomp I hM0 a0 W0'
      hW0'_fst hW0_hom hk1 hm01 hm1s hN0 hM1
  obtain ⟨a1, Ξ1, ζ1, hda1_m0, hW1_a1, hζ1, hζ1_val⟩ :=
    step2_loc1 SA hv c.R t0 t1 ht01 (c.data.units t u)
      (closedPt c t hs1 p (hx_lt.le.trans hlt.le)) u1 W1 bdv1 hloc1 I y0 p1 hM0 w c1 href1 v
      hk1 hm01 hm1s hM1
  obtain ⟨r_sl, ξ_sl, hx_sl_eq⟩ :=
    step3_descent SA hv c.R t0 t1 ht01 (c.data.units t u)
      (closedPt c t hs0 p hx_lt.le) (closedPt c t hs1 p (hx_lt.le.trans hlt.le))
      (pointK_compat SA _ _ rfl) σ hσ W1 I y0 p1 hM0 a0 hk1 hm01 hm1s hM1
      b0 r_exc Ξ0 hdb0 hW1_step1 a1 Ξ1 hda1_m0 hW1_a1
  exact extract_cornerReliefMatch SA hv c.R ht01
    (closedPt c t hs0 p hx_lt.le) (closedPt c t hs1 p (hx_lt.le.trans hlt.le))
    (pointK_compat SA _ _ rfl) u1 u0 σ I y0 p0 p1 hm01 hm1s
    {r : CornerStrata c.F.toFlowCategoryDiagram t u | r < t1 ∧ r ≠ t0}
    (fun h => h.2 rfl) w v c1 a0 b0 a1 r_sl ξ_sl ζ0 ζ1
    hda0 hdb0 hda1_m0 hx_sl_eq hζ0 hζ1 hζ1_val

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Chain

end

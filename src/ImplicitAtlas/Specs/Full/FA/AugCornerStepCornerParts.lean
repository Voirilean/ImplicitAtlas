/-
Statements of the three flat children of `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER`
(chart-level corner excision descent across a codimension-one face `s0 < s1 ≤ u`):
1. `StepCornerExciseStatement`: cross-product compatibility of `BaseCornerRel` with
   `HA.pointCross`, and excision uniqueness of `ProdCornerRel`.
2. `StepCornerOrientStatement`: restriction of canonical chart reference maps `mu1 ↦ mu0` and
   orientation compatibility `BaseCornerRel ... (σ • c1) c0`.
3. `StepCornerChainStatement`: slice localization of `HasCornerBdDecomp` and
   `IsLocalConeBdValueAt` on `W1` to `ProdCornerRel`.
Shared by the three children and by the sorry-free reduction of the parent card.
-/
import ImplicitAtlas.Specs.Full.FA.AugCornerStepParts

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts

section CornerExcision

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA)

def kappaReg (t s : S) (hts : t ≤ s) (I : Finset ι) :
    C((closedAtlas SA hv t).Regular I, (closedAtlas SA hv s).Regular I) where
  toFun y := ⟨⟨y.val.val, le_trans y.val.property hts⟩, y.property⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) _

theorem kappaReg_injective (t s : S) (hts : t ≤ s) (I : Finset ι) :
    Function.Injective (kappaReg SA hv t s hts I) := by
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) h))

def inclBd (t s : S) (hts : t < s) (I : Finset ι) :
    C(GA.BoundaryRegular (closedAtlas SA hv t) I, GA.BoundaryRegular (closedAtlas SA hv s) I) where
  toFun y := ⟨kappaReg SA hv t s hts.le I y.val, lt_trans y.property hts⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((kappaReg SA hv t s hts.le I).continuous.comp continuous_subtype_val) _

theorem inclBd_injective (t s : S) (hts : t < s) (I : Finset ι) :
    Function.Injective (inclBd SA hv t s hts I) := by
  intro a b h
  exact Subtype.ext (kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val h))

def faceIncl (t s : S) (hts : t < s) (I : Finset ι) :
    C((closedAtlas SA hv t).Regular I, GA.BoundaryRegular (closedAtlas SA hv s) I) where
  toFun y := ⟨kappaReg SA hv t s hts.le I y, lt_of_le_of_lt y.val.property hts⟩
  continuous_toFun := Continuous.subtype_mk (kappaReg SA hv t s hts.le I).continuous _

def otherFaces (t s : S) (hts : t < s) (I : Finset ι) :
    Set (GA.BoundaryRegular (closedAtlas SA hv s) I) :=
  {z | ∃ r : S, r < s ∧ r ≠ t ∧ SA.chartLevel I z.val.val.val ≤ r}

def CornerSplitRel (R : Type) [CommRing R]
    {Y M0 A : Type} [TopologicalSpace Y] [TopologicalSpace M0] [TopologicalSpace A]
    (y1 : Y) (y0 : M0) (a0 : A)
    (f0 : C(M0, Y)) (hf0 : Set.MapsTo f0 ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y))
    (i0 : C(A, M0)) (hi0 : Set.MapsTo i0 ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0))
    (G : Set Y) (n1 n0 : ℕ)
    (c1 : (HA.singularPair R ({y1}ᶜ : Set Y)).homology n1)
    (c0 : (HA.singularPair R ({a0}ᶜ : Set A)).homology n0) : Prop :=
  ∃ (z1 : (HA.singularPair R ({y1}ᶜ : Set Y)).cycles n1)
    (a : (HA.singularPair R ({y0}ᶜ : Set M0)).X n1)
    (b : (HA.singularPair R (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G)).X n1)
    (z0 : (HA.singularPair R ({a0}ᶜ : Set A)).cycles n0),
    ((HA.singularPair R ({y1}ᶜ : Set Y)).homologyπ n1).hom z1 = c1 ∧
    ((HA.singularPair R ({a0}ᶜ : Set A)).homologyπ n0).hom z0 = c0 ∧
    ((HA.singularPair R ({y1}ᶜ : Set Y)).iCycles n1).hom z1 =
      ((HA.pairMap R ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y) f0 hf0).f n1).hom a +
      ((HA.pairMap R (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) ({y1}ᶜ : Set Y)
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h)).f n1).hom b ∧
    ((HA.singularPair R ({y0}ᶜ : Set M0)).d n1 n0).hom a =
      ((HA.pairMap R ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0) i0 hi0).f n0).hom
        (((HA.singularPair R ({a0}ᶜ : Set A)).iCycles n0).hom z0)

def BaseCornerRel (R : Type) [CommRing R] (t s : S) (hts : t < s) (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (c1 : GA.boundaryLine (closedAtlas SA hv s) I
      (inclBd SA hv t s hts I y0).val (inclBd SA hv t s hts I y0).property R)
    (c0 : GA.boundaryLine (closedAtlas SA hv t) I y0.val y0.property R) : Prop :=
  CornerSplitRel R
    (inclBd SA hv t s hts I y0) y0.val y0
    (faceIncl SA hv t s hts I)
    (fun _ hz h =>
      hz (kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val (Set.mem_singleton_iff.mp h))))
    ⟨Subtype.val, continuous_subtype_val⟩
    (fun _ hz h => hz (Subtype.ext (Set.mem_singleton_iff.mp h)))
    (otherFaces SA hv t s hts I)
    (GA.regDim (closedAtlas SA hv s) I - 1)
    (GA.regDim (closedAtlas SA hv t) I - 1)
    c1 c0

def ProdCornerRel (R : Type) [CommRing R] (t s : S) (hts : t < s) (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (α1 : (boundarySlicePair (closedAtlas SA hv s) R I
      (inclBd SA hv t s hts I y0)).homology
      (GA.regDim (closedAtlas SA hv s) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (α0 : (boundarySlicePair (closedAtlas SA hv t) R I y0).homology
      (GA.regDim (closedAtlas SA hv t) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))) : Prop :=
  CornerSplitRel R
    (inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
    (y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
    (y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
    ⟨fun z => (faceIncl SA hv t s hts I z.1, z.2),
      (faceIncl SA hv t s hts I).continuous.prodMap continuous_id⟩
    (fun _ hz h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)
      exact hz (Prod.ext (kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val h1)) h2))
    ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩
    (fun _ hz h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)
      exact hz (Prod.ext (Subtype.ext h1) h2))
    (otherFaces SA hv t s hts I ×ˢ (Set.univ : Set (GA.E SA.atlas.lab (Finset.univ \ I))))
    (GA.regDim (closedAtlas SA hv s) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
    (GA.regDim (closedAtlas SA hv t) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
    α1 α0

end CornerExcision

def StepCornerExciseStatement : Prop :=
  ∀ {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (t s : S) (hts : t < s)
    (hdim : SA.baseStrata.dim s = SA.baseStrata.dim t + 1) (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I),
    (∀ (u1 : GA.NormalProductLaws (closedAtlas SA hv s) R)
      (u0 : GA.NormalProductLaws (closedAtlas SA hv t) R)
      (c1 : GA.boundaryLine (closedAtlas SA hv s) I
        (inclBd SA hv t s hts I y0).val (inclBd SA hv t s hts I y0).property R)
      (c0 : GA.boundaryLine (closedAtlas SA hv t) I y0.val y0.property R)
      (v : GA.ObsLine SA.atlas.lab (Finset.univ \ I) R),
      BaseCornerRel SA hv R t s hts I y0 c1 c0 →
      ProdCornerRel SA hv R t s hts I y0
        (HA.pointCross R u1.leibniz (inclBd SA hv t s hts I y0)
          (0 : GA.E SA.atlas.lab (Finset.univ \ I))
          (GA.regDim (closedAtlas SA hv s) I - 1)
          (GA.dimE SA.atlas.lab (Finset.univ \ I)) (c1 ⊗ₜ[R] v))
        (HA.pointCross R u0.leibniz y0
          (0 : GA.E SA.atlas.lab (Finset.univ \ I))
          (GA.regDim (closedAtlas SA hv t) I - 1)
          (GA.dimE SA.atlas.lab (Finset.univ \ I)) (c0 ⊗ₜ[R] v))) ∧
    (∀ (α1 : (boundarySlicePair (closedAtlas SA hv s) R I
          (inclBd SA hv t s hts I y0)).homology
          (GA.regDim (closedAtlas SA hv s) I - 1 +
            GA.dimE SA.atlas.lab (Finset.univ \ I)))
      (α0 α0' : (boundarySlicePair (closedAtlas SA hv t) R I y0).homology
          (GA.regDim (closedAtlas SA hv t) I - 1 +
            GA.dimE SA.atlas.lab (Finset.univ \ I))),
      ProdCornerRel SA hv R t s hts I y0 α1 α0 →
      ProdCornerRel SA hv R t s hts I y0 α1 α0' →
      α0 = α0')

def StepCornerOrientStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (s0 s1 u : c.F.X.Strata t)
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (p : c.F.X.obj t)
    (hx_lt : (c.F.toFlowCategoryDiagram.stratification t).level p < s0)
    (r1 : c.R) (sec1 : ∀ z : CornerSpace c.F.toFlowCategoryDiagram t s1, ↥((c.ω.O t s1).fiber z))
    (σ : c.R) (hσ : σ * σ = 1)
    (mu1 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t hs1).charts.space I,
        (c.Atl.atlas t s1).atlas.charts.space (I.image (cornerRefIdx c t hs1)))),
    IsCornerRefMap c t hs1 mu1 →
    ∃ mu0 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
        C((closedA c.data t hs0).charts.space I,
          (c.Atl.atlas t s0).atlas.charts.space (I.image (cornerRefIdx c t hs0))),
      IsCornerRefMap c t hs0 mu0 ∧
      ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
        (y0 : GA.BoundaryRegular (closedA c.data t hs0) I)
        (hf0 : GA.Foot (closedA c.data t hs0).transitions ∅ I y0.val.val
          ((closedA c.data t hs0).base (closedPt c t hs0 p hx_lt.le)))
        (w : GA.ObsLine (closedA c.data t hs0).lab I c.R)
        (c0 : GA.boundaryLine (closedA c.data t hs0) I y0.val y0.property c.R),
        RefBdValue (closedA c.data t hs0) c.R (c.Atl.atlas t s0).atlas
          (c.ω.O t s0) (c.ω.isOrientation t s0) (cornerRefIdx c t hs0) mu0
          ⟨p, hx_lt.le⟩ ((σ * r1) ⊗ₜ[ℤ] c.ω.d t s1 sec1 s0 hlt.le p hx_lt.le) I y0 w c0 →
        ∃ c1 : GA.boundaryLine (closedA c.data t hs1) I
            (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).val
            (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).property
            c.R,
          RefBdValue (closedA c.data t hs1) c.R (c.Atl.atlas t s1).atlas
            (c.ω.O t s1) (c.ω.isOrientation t s1) (cornerRefIdx c t hs1) mu1
            ⟨p, hx_lt.le.trans hlt.le⟩ (r1 ⊗ₜ[ℤ] sec1 ⟨p, hx_lt.le.trans hlt.le⟩)
            I (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0) w c1 ∧
          BaseCornerRel (c.subB.atlas t u) (c.data.valid t u) c.R
            ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0 (σ • c1) c0

def StepCornerChainStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (s0 s1 u : c.F.X.Strata t)
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (p : c.F.X.obj t)
    (hx_lt : (c.F.toFlowCategoryDiagram.stratification t).level p < s0)
    (u1 : GA.NormalProductLaws (closedA c.data t hs1) c.R)
    (u0 : GA.NormalProductLaws (closedA c.data t hs0) c.R)
    (σ : c.R) (hσ : σ * σ = 1)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))).cycles 0)
    (W0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).cycles 0),
    HasCornerBdDecomp c t hlt hcodim hs1 hs0 p hx_lt.le σ W1 W0 →
    ∀ (bdv1 : ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
        (y : GA.BoundaryRegular (closedA c.data t hs1) I),
        GA.Foot (closedA c.data t hs1).transitions ∅ I y.val.val
          ((closedA c.data t hs1).base (closedPt c t hs1 p (hx_lt.le.trans hlt.le))) →
        GA.ObsLine (closedA c.data t hs1).lab I c.R →
        GA.boundaryLine (closedA c.data t hs1) I y.val y.property c.R → Prop),
      IsLocalConeBdValueAt (closedA c.data t hs1) c.R (c.data.units t u) u1
        (closedPt c t hs1 p (hx_lt.le.trans hlt.le)) W1 bdv1 →
      ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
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
          (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).cycles 0),
        (((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
            (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).iCycles 0).hom
            W0').1 =
          ((HA.vertexIncl (bdDiagram (closedA c.data t hs0) c.R (c.data.units t u)
              (pointK (closedPt c t hs0 p hx_lt.le))) I).f (0 + 1)).hom
            (((boundaryChains (closedA c.data t hs0) c.R I I
                (pointK (closedPt c t hs0 p hx_lt.le))).extendXIso
                (chainIndex (chainShift (closedA c.data t hs0))) hM0).inv.hom
              (((boundarySliceChainMap (closedA c.data t hs0) c.R I
                (pointK (closedPt c t hs0 p hx_lt.le))).f _).hom a0)) →
        ((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
            (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).homologyπ 0).hom W0 =
          ((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
            (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).homologyπ 0).hom
            W0' →
        ∀ (w : GA.ObsLine (closedA c.data t hs0).lab I c.R)
          (c1 : GA.boundaryLine (closedA c.data t hs1) I
            (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).val
            (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).property
            c.R),
          bdv1 I (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0)
            p1 w c1 →
          ∀ (v : GA.ObsLine (closedA c.data t hs0).lab (Finset.univ \ I) c.R)
            (ζ0 : (boundarySlicePair (closedA c.data t hs0) c.R I y0).cycles
              (GA.regDim (closedA c.data t hs0) I - 1 +
                GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))),
            ((boundarySlicePair (closedA c.data t hs0) c.R I y0).iCycles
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
                    GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom a0 →
            ProdCornerRel (c.subB.atlas t u) (c.data.valid t u) c.R
              ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0
              (HA.pointCross c.R u1.leibniz
                (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0)
                (0 : GA.E (closedA c.data t hs1).lab (Finset.univ \ I))
                (GA.regDim (closedA c.data t hs1) I - 1)
                (GA.dimE (closedA c.data t hs1).lab (Finset.univ \ I)) ((σ • c1) ⊗ₜ[c.R] v))
              (((boundarySlicePair (closedA c.data t hs0) c.R I y0).homologyπ
                (GA.regDim (closedA c.data t hs0) I - 1 +
                  GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom ζ0)

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts

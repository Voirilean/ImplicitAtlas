import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Specs.Full.FA.ResolutionData
import ImplicitAtlas.Specs.Full.FA.RegularCounting
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Reduce.Main
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.Basic

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
Lemma 5.2.6 in virtual dimension zero, read on a cone cycle: for an everywhere regular closed
atlas of dimension zero, the pushforward of the class of a cone cycle is the sum of its local
values (compare (7.8.1)–(7.8.2)).

The weight of a point is its local value; no stabilizer factor occurs, because the covering
groups act freely over the regular locus of the empty chart.

Signs do not depend on `dim E`: `obsCross w v` and `pointCross (η w ⊗ v)` both take the factors in
the order `I`, `A ∖ I`, so no `(-1)^{n·m}` appears.  Hand check for one point with `dim E = 1` and
`s t = σ t`: if `η e = k · s_*⁻¹ e` then the pushforward is `k · [E]`.
-/

noncomputable section

namespace ImplicitAtlas.Full.VA

open CategoryTheory
open scoped Classical TensorProduct

/-- `c` is the class of the constant simplex at `y` in degree zero local homology. -/
def IsPtClass (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] (y : M) (n : ℕ)
    (c : (HA.singularPair R ({y}ᶜ : Set M)).homology n) : Prop :=
  n = 0 ∧ ∃ z : (HA.singularPair R ({y}ᶜ : Set M)).cycles n,
    ((HA.singularPair R ({y}ᶜ : Set M)).homologyπ n).hom z = c ∧
    ((HA.singularPair R ({y}ᶜ : Set M)).iCycles n).hom z =
      ((HA.singularPairProj R ({y}ᶜ : Set M)).f n).hom
        (Finsupp.single
          (ContinuousMap.const (↥(SimplexCategory.toTop.obj (SimplexCategory.mk n))) y) (1 : R) :
          HA.singularChain R M n)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- Point count for a closed, everywhere regular atlas of dimension zero. -/
def RegularPointCountStatement : Prop :=
  d = 0 → A.charts.reg ∅ = Set.univ → A.boundary = ∅ → GA.LocallyOrientable A →
  ∀ (u : GA.NormalProductLaws A R)
    (W : (HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
    (int : ∀ (x : X) (I : Finset ι) (y : A.Regular I),
      GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (bdv : ∀ (x : X) (I : Finset ι) (y : GA.BoundaryRegular A I),
      GA.Foot A.transitions ∅ I y.val.val (A.base x) → GA.ObsLine A.lab I R →
      GA.boundaryLine A I y.val y.property R → Prop)
    (r : X → R),
    (∀ x, IsConeValueAt A R h u W x (int x) (bdv x)) →
    (∀ x, ∃ (y : A.Regular ∅) (p : GA.Foot A.transitions ∅ ∅ y.val (A.base x))
        (hy : y.val ∉ A.charts.bd ∅) (w : GA.ObsLine A.lab ∅ R) (c : GA.interiorLine A ∅ y R),
        IsPtClass R (0 : GA.E A.lab ∅) (GA.dimE A.lab ∅) w ∧
        IsPtClass R y (GA.regDim A ∅) c ∧ int x ∅ y p hy w (r x • c)) →
    ∀ (z : ((virtualRel A R h).obj (fullSupport X)).cycles d),
      HEq ((((virtualRel A R h).obj (fullSupport X)).iCycles d).hom z)
        (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).iCycles
          0).hom W).2 →
      ∀ τ : (vectorMinus R A.lab Finset.univ).homology 0 →ₗ[R] R,
        IsObstructionTrace R A.lab τ →
        τ (virtualPushClass A R h
          ((((virtualRel A R h).obj (fullSupport X)).homologyπ d).hom z)) = ∑ᶠ x, r x

end ImplicitAtlas.Full.VA
end


/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
(7.8.2), the augmented side: when every chart is regular and the virtual dimension is zero,
`s_*` of the chain `λ` is, up to a boundary, the vertex inclusion of the pushforward of a cone
cycle of the top closed stratum whose local values are those of the orientation section.

Only this case of (7.3.5) is needed: the top closed stratum is a closed manifold of dimension
zero and the other strata are empty.  `AugmentedQuasiIsoStatement` in general is not claimed.

Use in (7.8.2): `orientEval x g` can be taken to be the integer coefficient, with respect to the
point classes, of `ω.isOrientation t top ∅ x y₀ _ g`, which depends only on `A` and `ω`.  It agrees
with the value read through `ρ` by `PullbackIdentification.θ_interior` (at `I = ∅`) and `θ_ω`.
The point count of the pushforward is `VA.RegularPointCountStatement`, and `fund_class`
(`RegularMatrixCoefficient.Count` imports it from `Reduce`) compares the two multiples of `[E]`.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.RegularMatrixCoefficient

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.FA.AugmentedFlow
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

def RegularAugmentedStatement : Prop :=
  ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R], IsEverywhereRegular A.toCornerAtlas →
    ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
      (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0)
      (hs : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t),
      letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
        Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
      let top := FModule.Strata.top ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs
      let B := closedA ρ.augData t (le_refl top)
      let units := ρ.augData.units t top
      let d := (ρ.subAtlasB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩
      d = 0 ∧ B.charts.reg ∅ = Set.univ ∧ B.boundary = ∅ ∧ GA.LocallyOrientable B ∧
      ∃ (u : GA.NormalProductLaws B R)
        (W : (HA.cone ((virtualBoundaryArrow B R units).app
          ⟨Set.univ, isCompact_univ⟩)).cycles 0)
        (zW : ((virtualRel B R units).obj (fullSupport _)).cycles d)
        (cv : (vectorMinus R B.lab Finset.univ).cycles 0)
        (y : (ρ.obstruction.obj t).X (-1)),
        HEq ((((virtualRel B R units).obj (fullSupport _)).iCycles d).hom zW)
          (((HA.cone ((virtualBoundaryArrow B R units).app
            ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).2 ∧
        (∀ x, IsConeValueAt B R units u W x
          (fun I y' _ hy w c => ResolutionPinning.IntValue ρ.augData top
            (ρ.pullbackAtlas.atlas t top).atlas (ρ.pullbackOrientation.O t top)
            (ρ.pullbackOrientation.isOrientation t top)
            (fun a => ⟨a.1, (ρ.subAtlasB_index a.1.1.triple a.2).val⟩)
            (fun J => ⟨fun z => ρ.subAtlasB_chartHomeo t top J z.val,
              (ρ.subAtlasB_chartHomeo t top J).continuous.comp continuous_subtype_val⟩)
            x ((1 : R) ⊗ₜ[ℤ] ρ.pullbackOrientation.ω t hs x.val) I y' hy w c)
          (fun I y' _ w c => ResolutionPinning.BdValue ρ.augData top
            (ρ.pullbackAtlas.atlas t top).atlas (ρ.pullbackOrientation.O t top)
            (ρ.pullbackOrientation.isOrientation t top)
            (fun a => ⟨a.1, (ρ.subAtlasB_index a.1.1.triple a.2).val⟩)
            (fun J => ⟨fun z => ρ.subAtlasB_chartHomeo t top J z.val,
              (ρ.subAtlasB_chartHomeo t top J).continuous.comp continuous_subtype_val⟩)
            x ((1 : R) ⊗ₜ[ℤ] ρ.pullbackOrientation.ω t hs x.val) I y' w c)) ∧
        ((vectorMinus R B.lab Finset.univ).homologyπ 0).hom cv =
          virtualPushClass B R units
            ((((virtualRel B R units).obj (fullSupport _)).homologyπ d).hom zW) ∧
        ((ρ.obstruction.obj t).XIsoOfEq
            (show FreeResolution.cochainDegree t = 0 by
              unfold FreeResolution.cochainDegree; omega)).hom.hom
            (((ρ.sStarData.app t).f (FreeResolution.cochainDegree t)).hom
              (ρ.chainSystem.chain t)) -
          ((ρ.obsIso t).inv.f 0).hom
            (((HA.vertexIncl (Resolution.obsDiagB (ρ.augObsCoh t)) top).f 0).hom
              (((vectorMinus R B.lab Finset.univ).iCycles 0).hom cv)) =
          ((ρ.obstruction.obj t).d (-1) 0).hom y

end ImplicitAtlas.Full.FA.RegularMatrixCoefficient
end

noncomputable section

namespace ImplicitAtlas.Full.FA.RegularMatrixCoefficient

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.FA.AugmentedFlow
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- The point of `X(f σ, p, q)` below a point of the top closed stratum of the pulled back atlas,
read through an identification of the pullback. -/
abbrev basePoint {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A}
    {Y : SemiBase.{0}} {f : SemiBase.Hom Y Z}
    {F : EquivariantFlowCategoryDiagram Y (Generators.pullback f P) H}
    {B : EquivariantCornerAtlas F} {c : CornerAtlas.EquivariantCoherentOrientation F B}
    (pid : PullbackIdentification A ω f B c) (t : FlowTriple (Generators.pullback f P))
    (s : F.X.Strata t) (x : CornerSpace F.toFlowCategoryDiagram t s) :
    E.X.obj (t.along f) :=
  (pid.e t s x).val

/-- The remaining input of the parent card: a functional on the orientation fibres of `ω`, built
from `E`, `A`, `ω` only, which is the coefficient read by `IntValue` at interior points. -/
def OrientEvalStatement : Prop :=
  ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R], IsEverywhereRegular A.toCornerAtlas →
    ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
        (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
        ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
    ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
      (pid : PullbackIdentification A ω ρ.toSemiMap.toHom ρ.pullbackAtlas ρ.pullbackOrientation)
      (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0)
      (hs : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t)
      (hE : E.X.Supp (t.along ρ.toSemiMap.toHom)),
      letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
        Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
      let top := FModule.Strata.top ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs
      let B := closedA ρ.augData t (le_refl top)
      ∀ x : ↥(VA.closedStratum (ρ.subAtlasB.atlas t top).baseStrata ⟨top, le_refl top⟩),
        ∃ (y : B.Regular ∅) (p : GA.Foot B.transitions ∅ ∅ y.val (B.base x))
          (hy : y.val ∉ B.charts.bd ∅) (w : GA.ObsLine B.lab ∅ R)
          (c : GA.interiorLine B ∅ y R),
          IsPtClass R (0 : GA.E B.lab ∅) (GA.dimE B.lab ∅) w ∧
          IsPtClass R y (GA.regDim B ∅) c ∧
          ResolutionPinning.IntValue ρ.augData top
            (ρ.pullbackAtlas.atlas t top).atlas (ρ.pullbackOrientation.O t top)
            (ρ.pullbackOrientation.isOrientation t top)
            (fun a => ⟨a.1, (ρ.subAtlasB_index a.1.1.triple a.2).val⟩)
            (fun J => ⟨fun z => ρ.subAtlasB_chartHomeo t top J z.val,
              (ρ.subAtlasB_chartHomeo t top J).continuous.comp continuous_subtype_val⟩)
            x ((1 : R) ⊗ₜ[ℤ] ρ.pullbackOrientation.ω t hs x.val) ∅ y hy w
            (((orientWeight E ω orientEval (t.along ρ.toSemiMap.toHom) hE
              (basePoint pid t top x.val) : ℤ) : R) • c)

/-- A multiple of the fundamental cycle which is a boundary is zero. -/
theorem fund_injective {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ} {R : Type} [CommRing R]
    (ρ : ResolutionData E A ω R n)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (hs : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t) (a : R)
    (u : (ρ.obstruction.obj t).X (-1))
    (h : a • ρ.fundamentalCycle t = ((ρ.obstruction.obj t).d (-1) 0).hom u) : a = 0 := by
  let W := ρ.obstruction.obj t
  set Q := ρ.replacement.Q.obj t with hQdef
  set π := ρ.replacement.π.app t with hπdef
  have hqis : ∀ i, Function.Bijective (HomologicalComplex.homologyMap π i).hom := by
    intro i
    have : IsIso (HomologicalComplex.homologyMap π i) := ρ.replacement.qis t i
    exact ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap π i)
  have hsurj : ∀ i, Function.Surjective (π.f i).hom := fun i => ρ.replacement.surj t i
  set Ef : W.X 0 := ρ.fundamentalCycle t with hEf
  obtain ⟨cE, hcE⟩ := exists_cycle0 W Ef (ρ.fundamentalCycle_closed t)
  obtain ⟨b, hb⟩ := (hqis 0).2 ((W.homologyπ 0).hom cE)
  obtain ⟨cw, rfl⟩ := homologyπ_surj Q 0 b
  rw [homologyMap_class] at hb
  have h0 : (W.homologyπ 0).hom ((HomologicalComplex.cyclesMap π 0).hom cw - cE) = 0 := by
    rw [map_sub, hb, sub_self]
  obtain ⟨u1, hu1⟩ := boundary_of_class_zero _ _ h0
  obtain ⟨b1, hb1⟩ := hsurj (-1) u1
  set w : Q.X 0 := (Q.iCycles 0).hom cw - (Q.d (-1) 0).hom b1 with hw
  have hπw : (π.f 0).hom w = Ef := by
    rw [hw, map_sub, ← comm_apply, hb1, hu1, map_sub, iCycles_cyclesMap, hcE]
    abel
  have hdw : (Q.d 0 1).hom w = 0 := by
    rw [hw, map_sub, d_iCycles0, d_d_apply, sub_zero]
  obtain ⟨b2, hb2⟩ := hsurj (-1) u
  set v : Q.X 0 := a • w - (Q.d (-1) 0).hom b2 with hv
  have hdv : (Q.d 0 1).hom v = 0 := by
    rw [hv, map_sub, map_smul, hdw, d_d_apply, smul_zero, sub_zero]
  have hπv : (π.f 0).hom v = 0 := by
    rw [hv, map_sub, map_smul, hπw, ← comm_apply, hb2]
    exact sub_eq_zero.mpr h
  obtain ⟨cv, hcv⟩ := exists_cycle0 Q v hdv
  have hcls : (Q.homologyπ 0).hom cv = 0 := by
    apply (hqis 0).1
    rw [map_zero, homologyMap_class]
    have : (HomologicalComplex.cyclesMap π 0).hom cv = 0 := by
      apply (ModuleCat.mono_iff_injective (W.iCycles 0)).mp inferInstance
      rw [iCycles_cyclesMap, hcv, hπv, map_zero]
    rw [this, map_zero]
  obtain ⟨u2, hu2⟩ := boundary_of_class_zero _ _ hcls
  rw [hcv] at hu2
  set μ := ρ.fundamentalMap.app t with hμ
  have hμd : ∀ x : Q.X (-1), (μ.f 0).hom ((Q.d (-1) 0).hom x) = 0 := by
    intro x
    rw [← comm_apply]
    have : Subsingleton ↥((ρ.const.obj t).X (-1)) := ρ.const_vanish t (-1) (by omega)
    rw [Subsingleton.elim ((μ.f (-1)).hom x) 0, map_zero]
  have hμw : (μ.f 0).hom w = (ρ.constIso t) 1 := ρ.fundamental_to_one t hs w hdw hπw
  have hμa : (ρ.constIso t) a = 0 := by
    have e : a • w = (Q.d (-1) 0).hom b2 + (Q.d (-1) 0).hom u2 := by
      rw [hu2, hv]
      abel
    have := congrArg (μ.f 0).hom e
    rwa [map_add, map_smul, hμd, hμd, add_zero, hμw, ← map_smul, smul_eq_mul, mul_one] at this
  exact (ρ.constIso t).map_eq_zero_iff.mp hμa

/-- The parent card from its two children and the orientation functional. -/
theorem assembly
    (h1 : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R), VA.RegularPointCountStatement A R h)
    (h2 : RegularAugmentedStatement) (h3 : OrientEvalStatement) :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (hfin : ZeroVirtualDimensionFinite E),
    IsEverywhereRegular A.toCornerAtlas →
    ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
        (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
        ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
      ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
        (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0),
        ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t →
        ∀ (c : R) (y : (ρ.obstruction.obj t).X (-1)),
          ((ρ.obstruction.obj t).XIsoOfEq
              (show FreeResolution.cochainDegree t = 0 by
                unfold FreeResolution.cochainDegree; omega)).hom.hom
            (((ρ.sStarData.app t).f (FreeResolution.cochainDegree t)).hom
              (ρ.chainSystem.chain t)) - c • ρ.fundamentalCycle t =
            ((ρ.obstruction.obj t).d (-1) 0).hom y →
          c = (regularTripleCount E ω orientEval hfin (t.along ρ.toSemiMap.toHom) : R) := by
  intro X P H _ E A ω R _ hfin hreg
  obtain ⟨orientEval, h3'⟩ := h3 X P H E A ω R hreg
  refine ⟨orientEval, ?_⟩
  intro n ρ t ht hs c y hc
  letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  obtain ⟨pid⟩ := ρ.pullback_pinned
  have htE : (t.along ρ.toSemiMap.toHom).vdim = 0 := (vdim_along _ t).trans ht
  set top := FModule.Strata.top ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs with htop
  set B := closedA ρ.augData t (le_refl top) with hB
  have hE : E.X.Supp (t.along ρ.toSemiMap.toHom) :=
    (FModule.Strata.nonempty_iff E.X _).1 ⟨pid.κ t top⟩
  obtain ⟨hd, hregB, hbd, hlo, u, W, zW, cv, y1, hz, hcone, hcv, heq⟩ :=
    h2 X P H E A ω R hreg ρ t ht hs
  set r : ↥(VA.closedStratum (ρ.subAtlasB.atlas t top).baseStrata ⟨top, le_refl top⟩) → R :=
    fun x => ((orientWeight E ω orientEval (t.along ρ.toSemiMap.toHom) hE
      (basePoint pid t top x.val) : ℤ) : R) with hr
  have hu : GA.UnitsAt B.lab R := ρ.augData.units t top
  obtain ⟨τ, hτ⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.exists_trace R B.lab hu
  have hcount := h1 B R (ρ.augData.units t top) hd hregB hbd hlo u W _ _ r hcone
    (h3' ρ pid t ht hs hE) zW hz τ hτ
  rw [← hcv] at hcount
  -- the class of `cv` is `N` times the class of the fundamental cycle
  set v0 := ρ.topVectorCycle t hs with hv0
  have hfc : IsFundCycle B.lab Finset.univ v0.val :=
    isFundCycle_of_vectorCycle (R := R) B.lab Finset.univ v0
  obtain ⟨cx, hcx, hbij⟩ := fund_class B.lab Finset.univ hu v0.val hfc
  have hτx : τ (((vectorMinus R B.lab Finset.univ).homologyπ 0).hom cx) = 1 :=
    ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.trace_fundCycle B.lab τ hτ v0.val
      hfc cx hcx
  set N : R := ∑ᶠ x, r x with hN
  have hclass : ((vectorMinus R B.lab Finset.univ).homologyπ 0).hom (cv - N • cx) = 0 := by
    obtain ⟨s, hsx⟩ := hbij.2 (((vectorMinus R B.lab Finset.univ).homologyπ 0).hom cv)
    have hs' : s = N := by
      have := congrArg τ hsx
      rw [map_smul, hτx, smul_eq_mul, mul_one, hcount] at this
      exact this
    rw [map_sub, map_smul, ← hs']
    exact sub_eq_zero.mpr hsx.symm
  obtain ⟨b, hb⟩ := boundary_of_class_zero _ _ hclass
  rw [map_sub, map_smul, hcx] at hb
  -- transport to the obstruction complex
  set inc := HA.vertexIncl (Resolution.obsDiagB (ρ.augObsCoh t)) top with hinc
  have hfund : ((ρ.obsIso t).inv.f 0).hom ((inc.f 0).hom v0.val) = ρ.fundamentalCycle t := by
    rw [hinc, hv0, ← ρ.fundamentalCycle_eq t hs]
    have := congrArg (fun m => (m.f 0).hom (ρ.fundamentalCycle t)) (ρ.obsIso t).hom_inv_id
    exact this
  have hpush : ((ρ.obsIso t).inv.f 0).hom
        ((inc.f 0).hom (((vectorMinus R B.lab Finset.univ).iCycles 0).hom cv)) -
      N • ρ.fundamentalCycle t =
      ((ρ.obstruction.obj t).d (-1) 0).hom (((ρ.obsIso t).inv.f (-1)).hom ((inc.f (-1)).hom b)) := by
    rw [comm_apply, comm_apply]
    erw [hb, map_sub, map_sub, map_smul, map_smul, hfund]
  have hfin' : (N - c) • ρ.fundamentalCycle t = ((ρ.obstruction.obj t).d (-1) 0).hom
      (y - y1 - ((ρ.obsIso t).inv.f (-1)).hom ((inc.f (-1)).hom b)) := by
    rw [map_sub, map_sub, ← hc, ← heq, ← hpush, sub_smul]
    abel
  have hNc : N = c := sub_eq_zero.mp (fund_injective ρ t hs _ _ hfin')
  rw [← hNc]
  -- the sum over the pulled back stratum is the count of `X(f σ, p, q)`
  have htop' : pid.κ t top = FModule.Strata.top E.X (t.along ρ.toSemiMap.toHom) hE :=
    le_antisymm (FModule.Strata.le_top E.X _ hE _) (by
      have := (pid.κ t).monotone (FModule.Strata.le_top ρ.pullbackDiagram.toFlowCategoryDiagram.X
        t hs ((pid.κ t).symm (FModule.Strata.top E.X (t.along ρ.toSemiMap.toHom) hE)))
      rwa [OrderIso.apply_symm_apply] at this)
  have hbij' : Function.Bijective
      (fun x : ↥(VA.closedStratum (ρ.subAtlasB.atlas t top).baseStrata ⟨top, le_refl top⟩) =>
        basePoint pid t top x.val) := by
    constructor
    · intro x x' h
      have e1 : pid.e t top x.val = pid.e t top x'.val := Subtype.ext h
      exact Subtype.ext ((pid.e t top).injective e1)
    · intro ξ
      have hmem : (E.toFlowCategoryDiagram.stratification (t.along ρ.toSemiMap.toHom)).level ξ ≤
          pid.κ t top := by
        rw [htop']
        exact FModule.Strata.le_top E.X _ hE _
      set z := (pid.e t top).symm ⟨ξ, hmem⟩ with hz'
      refine ⟨⟨z, ((ρ.subAtlasB.atlas t top).baseStrata.level z).2⟩, ?_⟩
      show (pid.e t top z).val = ξ
      rw [hz', Homeomorph.apply_symm_apply]
  have hfinite : Finite (E.X.obj (t.along ρ.toSemiMap.toHom)) := hfin _ htE
  have hsum : (regularTripleCount E ω orientEval hfin (t.along ρ.toSemiMap.toHom) : R) = N := by
    unfold regularTripleCount
    rw [dif_pos hE]
    unfold regularFlowCountOfZeroDim
    rw [dif_pos (by unfold FlowTriple.vdim at htE; omega)]
    letI := Fintype.ofFinite (E.X.obj (t.along ρ.toSemiMap.toHom))
    rw [Int.cast_sum, hN, ← finsum_eq_sum_of_fintype]
    exact (finsum_comp_equiv (Equiv.ofBijective _ hbij')
      (f := fun ξ => ((orientWeight E ω orientEval (t.along ρ.toSemiMap.toHom) hE ξ : ℤ) : R))).symm
  exact hsum.symm

end ImplicitAtlas.Full.FA.RegularMatrixCoefficient

end

import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Subatlas.Restrict
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CylInto

/-!
# Transporting `VA.finiteFormula` and `VA.IsVFCWith` along an isomorphism (`AtlasMap`)

Using `UniversalFunctional.Enlargement.Reindex` (`phi`, `phiInv`, `comparisonSquare_transport`,
`virtualPushClass_natural`, `obstructionTrace_natural`, `slice_natural`, `relVertex_natural`,
`eval_natural_at`), any isomorphism `φ : AtlasMap (A₁.restrict T₁) (A₂.restrict T₂)` between
finite covering subatlases on the same compact Hausdorff space `X` with matching frames
transfers `VA.finiteFormula` (and hence `VA.IsVFCWith` by `Functional.formula_unique`).
-/

open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
open ImplicitAtlas.Full.GA.UniversalIdent

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- Dimension cast for `VA.IsVFCWith` on a `PreAtlas`. -/
theorem isVFCWith_congr_dim {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] {d d' : ℤ} (hd : d = d')
    {lab : GA.Labels.{0,0} ι} {P : GA.PreAtlas X lab} (hP : P.Valid d) (hP' : P.Valid d')
    (R : Type) [CommRing R] (h : GA.UnitsAt lab R) (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification (GA.Atlas.ofPre P hP) R O)
    (e' : GA.OrientationIdentification (GA.Atlas.ofPre P hP') R O)
    (he : HEq e e')
    (v : HA.compactCechH (VA.orientationComplex O (GA.Atlas.ofPre P hP).boundary) d →ₗ[R] R)
    (v' : HA.compactCechH (VA.orientationComplex O (GA.Atlas.ofPre P hP').boundary) d' →ₗ[R] R)
    (hv : HEq v v') :
    VA.IsVFCWith (GA.Atlas.ofPre P hP) R h O e v →
      VA.IsVFCWith (GA.Atlas.ofPre P hP') R h O e' v' := by
  subst hd
  obtain rfl : e = e' := eq_of_heq he
  obtain rfl : v = v' := eq_of_heq hv
  exact id

section GeneralReindex

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas X κ d} (φ : AtlasMap P Q)
  (hs : SuppIff φ) (hinv : DeformInverse φ)
  (R : Type) [CommRing R] (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
  (O : GA.OrientationSystem X R)

private theorem regDim_eq_of_atlasMap (I : Finset ι) :
    GA.regDim Q (φ.intervalEmb I) = GA.regDim P I := by
  unfold GA.regDim
  exact congrArg (fun k : ℕ => (d + (k : ℤ)).toNat) (dimE_eq (finI φ I)).symm

private theorem zerothMap_comp_apply_gen (j : HA.KArrow (HA.degreeZero (VA.virtualRel Q R hQ))
      (VA.orientationComplex O Q.boundary)) (K : KSet X) :
    VA.zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap (phi φ hs R hP hQ)) j) K =
      HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0 ≫ VA.zerothMap j K := by
  unfold VA.zerothMap HA.KArrow.comp HA.CompactCech.zeroKMap
  dsimp only
  rw [HomologicalComplex.comp_f, Category.assoc]
  have h1 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (((VA.virtualRel P R hP).obj K).homology 0)).inv ≫
      ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0)).f 0 =
      HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (((VA.virtualRel Q R hQ).obj K).homology 0)).inv := by
    have h := HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0
      (HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0)
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h
  rw [← Category.assoc, ← Category.assoc, h1]
  simp only [Category.assoc]

include hinv in
/-- Transporting `IsRelativeOrientationIdentification` backwards along an isomorphism `AtlasMap P Q`. -/
theorem formula_of_atlasMap
    (hbd : P.boundary = Q.boundary)
    (hregOpen : ∀ I, IsOpenEmbedding (regMap φ I))
    (hfoot : ∀ (I : Finset ι) (x : X) (y : P.Regular I),
      GA.Foot P.transitions ∅ I y.val (P.base x) →
        GA.Foot Q.transitions ∅ (φ.intervalEmb I) (regMap φ I y).val (Q.base x))
    (hnotbd : ∀ (I : Finset ι) (y : P.Regular I),
      y.val ∉ P.charts.bd I → (regMap φ I y).val ∉ Q.charts.bd (φ.intervalEmb I))
    (eP : GA.OrientationIdentification P R O)
    (eQ : GA.OrientationIdentification Q R O)
    (hframes : ∀ (I : Finset ι) (x : X) (y : P.Regular I)
      (p : GA.Foot P.transitions ∅ I y.val (P.base x))
      (p' : GA.Foot Q.transitions ∅ (φ.intervalEmb I) (regMap φ I y).val (Q.base x))
      (hy : y.val ∉ P.charts.bd I) (hy' : (regMap φ I y).val ∉ Q.charts.bd (φ.intervalEmb I))
      (s : O.fiber x) (w : GA.ObsLine P.lab I R)
      (hmY : Set.MapsTo (regMap φ I) {y}ᶜ {regMap φ I y}ᶜ),
      HEq ((eqToHom (GA.chartLine_of_not_bd Q (φ.intervalEmb I) (regMap φ I y) hy' R)).hom
            (eQ (φ.intervalEmb I) x (regMap φ I y) p' s ((obsLineIso (finI φ I) R).hom w)))
          (HA.pointMap R y (regMap φ I y) (GA.regDim P I) (regMap φ I) hmY
            ((eqToHom (GA.chartLine_of_not_bd P I y hy R)).hom (eP I x y p s w))))
    (uQ : GA.NormalProductLaws Q R) (uP : GA.NormalProductLaws P R)
    (j : HA.KArrow (HA.degreeZero (VA.virtualRel Q R hQ)) (VA.orientationComplex O Q.boundary))
    (hj : VA.IsRelativeOrientationIdentification Q R hQ O uQ eQ j)
    (j' : HA.KArrow (HA.degreeZero (VA.virtualRel P R hP)) (VA.orientationComplex O P.boundary))
    (hj' : ∀ K : KSet X, HEq (VA.zerothMap j' K)
      (HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0 ≫ VA.zerothMap j K)) :
    VA.IsRelativeOrientationIdentification P R hP O uP eP j' := by
  have hcast : ∀ (B₁ B₂ : Set X) (hB : B₁ = B₂) (K : KSet X)
      (f₁ : ((VA.virtualRel P R hP).obj K).homology 0 ⟶ (VA.orientationSections O B₁).obj K)
      (f₂ : ((VA.virtualRel P R hP).obj K).homology 0 ⟶ (VA.orientationSections O B₂).obj K),
      HEq f₁ f₂ → Function.Bijective f₂ → Function.Bijective f₁ := by
    rintro B₁ _ rfl K f₁ f₂ hf
    obtain rfl := eq_of_heq hf
    exact id
  refine ⟨fun K => ?_, ?_⟩
  · haveI := phi_isIso φ hs R hP hQ hinv K
    have hb : Function.Bijective
        (HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0 ≫ VA.zerothMap j K) := by
      show Function.Bijective (fun z => (VA.zerothMap j K).hom
        ((HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0).hom z))
      exact Function.Bijective.comp (hj.1 K) (ConcreteCategory.bijective_of_isIso
        (HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0))
    exact hcast P.boundary Q.boundary hbd K (VA.zerothMap j' K) _ (hj' K) hb
  · intro I K x hx y p hy hN c w v
    let y' := regMap φ I y
    have p' : GA.Foot Q.transitions ∅ (φ.intervalEmb I) y'.val (Q.base x) := hfoot I x y p
    have hy' : y'.val ∉ Q.charts.bd (φ.intervalEmb I) := hnotbd I y hy
    have hk : GA.regDim Q (φ.intervalEmb I) = GA.regDim P I := regDim_eq_of_atlasMap φ I
    have hl : GA.dimE Q.lab (Finset.univ \ φ.intervalEmb I) = GA.dimE P.lab (Finset.univ \ I) :=
      (dimE_eq (finC φ I)).symm
    have hN' : (chainIndex (VA.chainShift Q)).f
        (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) = 0 := by
      rw [show VA.chainShift Q = VA.chainShift P from φ.total_eq.symm]
      exact hN
    set c' := (HomologicalComplex.homologyMap (sliceTw φ hs R I K)
      (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom c with hc'
    set w' := (obsLineIso (finI φ I) R).hom w with hw'
    set v'' := castL (0 : GA.E Q.lab (Finset.univ \ φ.intervalEmb I)) hl
      ((obsLineIso (finC φ I) R).hom v) with hv''
    have key := formula_at Q R hQ O uQ eQ j hj (φ.intervalEmb I) K x hx y' p' hy'
      _ _ hk hl hN' c' w' v''
    have hw2 : castL (0 : GA.E Q.lab (Finset.univ \ φ.intervalEmb I)) hl.symm v'' =
        (obsLineIso (finC φ I) R).hom v := castL_castL _ hl _ _
    rw [hw2, hw', obsCross_natural φ R uP uQ I w v] at key
    have hmY : Set.MapsTo (regMap φ I) {y}ᶜ {y'}ᶜ := fun z hz hc =>
      hz (Set.mem_singleton_iff.2 ((hregOpen I).injective (Set.mem_singleton_iff.1 hc)))
    have hfg : Set.MapsTo (sliceIncl φ I)
        {((y, (0 : GA.E P.lab (Finset.univ \ I))) : VA.SliceSpace P I)}ᶜ
        {((y', (0 : GA.E Q.lab (Finset.univ \ φ.intervalEmb I))) :
          VA.SliceSpace Q (φ.intervalEmb I))}ᶜ := by
      intro m hm h
      apply hm
      apply Set.mem_singleton_iff.2
      have h1 : regMap φ I m.1 = y' := congrArg Prod.fst (Set.mem_singleton_iff.1 h)
      have h2 : obsEq (finC φ I) m.2 = 0 := congrArg Prod.snd (Set.mem_singleton_iff.1 h)
      exact Prod.ext ((hregOpen I).injective h1) ((obsEq (finC φ I)).map_eq_zero_iff.1 h2)
    have hopen : IsOpenEmbedding (sliceIncl φ I) :=
      (hregOpen I).prodMap (obsEq (finC φ I)).toHomeomorph.isOpenEmbedding
    haveI h1 : T2Space (Q.Regular (φ.intervalEmb I)) :=
      inferInstanceAs (T2Space {p // p ∈ Q.charts.reg (φ.intervalEmb I)})
    haveI h2 : T2Space (GA.E Q.lab (Finset.univ \ φ.intervalEmb I)) := t2_obstruction _ _
    haveI h3 : T2Space (VA.SliceSpace Q (φ.intervalEmb I)) :=
      @Prod.t2Space (Q.Regular (φ.intervalEmb I)) (GA.E Q.lab (Finset.univ \ φ.intervalEmb I))
        _ h1 _ h2
    have he0 : sliceIncl φ I (y, 0) = (y', 0) := Prod.ext rfl (map_zero (obsEq (finC φ I)))
    have inj := (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective (R := R)
      (sliceIncl φ I) hopen (y, 0) (y', 0) he0
      (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) hfg).1
    have evn := eval_natural_at φ hs R I K (VA.obsCross P R uP I w v) (y, 0)
      (VA.slice_point_mem P I K x hx y p) (y', 0) he0
      (VA.slice_point_mem Q (φ.intervalEmb I) K x hx y' p') hfg
    have lhs := (homology_comp_apply
      (VA.evalChains P.lab Finset.univ _ (VA.sliceChainAct P R I K) (VA.obsCross P R uP I w v) ≫
        VA.toPoint (VA.sliceSupport P I K) (y, 0) (VA.slice_point_mem P I K x hx y p))
      (HA.pairMap R _ _ (sliceIncl φ I) hfg)
      (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) c).symm.trans
      ((homology_congr evn.symm _ c).trans (homology_comp_apply (sliceTw φ hs R I K) _ _ c))
    apply inj
    change (HomologicalComplex.homologyMap (HA.pairMap R _ _ (sliceIncl φ I) hfg)
        (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom _ = _
    rw [lhs, ← hc']
    refine key.trans ?_
    have h3' : (HomologicalComplex.homologyMap (twisted φ hs R I I K)
          (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom
        ((HomologicalComplex.homologyMap (VA.sliceChainMap P R I K)
          (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom c) =
        (HomologicalComplex.homologyMap (VA.sliceChainMap Q R (φ.intervalEmb I) K)
          (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom c' :=
      (homology_comp_apply _ _ _ c).symm.trans
        ((homology_congr (slice_natural φ hs R I K).symm _ c).trans
          (homology_comp_apply _ _ _ c))
    have hval_fib : ∀ (B₁ B₂ : Set X) (hB : B₁ = B₂)
        (a₁ : (VA.orientationSections O B₁).obj K) (a₂ : (VA.orientationSections O B₂).obj K),
        HEq a₁ a₂ → (VA.valueAt O B₁ K x hx).hom a₁ = (VA.valueAt O B₂ K x hx).hom a₂ := by
      rintro B₁ _ rfl a₁ a₂ ha
      obtain rfl := eq_of_heq ha
      rfl
    have hval_heq : HEq
        ((VA.zerothMap j' K).hom
          ((VA.relVertexClass P R hP I K (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) hN).hom
            ((HomologicalComplex.homologyMap (VA.sliceChainMap P R I K)
              (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom c)))
        ((VA.zerothMap j K).hom
          ((VA.relVertexClass Q R hQ (φ.intervalEmb I) K
              (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) hN').hom
            ((HomologicalComplex.homologyMap (VA.sliceChainMap Q R (φ.intervalEmb I) K)
              (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom c'))) := by
      have harg := relVertex_natural φ hs R hP hQ I K
        (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) hN hN'
        ((HomologicalComplex.homologyMap (VA.sliceChainMap P R I K)
          (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom c)
      rw [h3'] at harg
      have hcomp : ∀ (B₁ B₂ : Set X) (hB : B₁ = B₂)
          (f₁ : ((VA.virtualRel P R hP).obj K).homology 0 ⟶ (VA.orientationSections O B₁).obj K)
          (f₂ : ((VA.virtualRel P R hP).obj K).homology 0 ⟶ (VA.orientationSections O B₂).obj K)
          (z : ((VA.virtualRel P R hP).obj K).homology 0),
          HEq f₁ f₂ → HEq (f₁.hom z) (f₂.hom z) := by
        rintro B₁ _ rfl f₁ f₂ z hf
        obtain rfl := eq_of_heq hf
        exact HEq.rfl
      have h1 := hcomp P.boundary Q.boundary hbd (VA.zerothMap j' K)
        (HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0 ≫ VA.zerothMap j K)
        ((VA.relVertexClass P R hP I K (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) hN).hom
          ((HomologicalComplex.homologyMap (VA.sliceChainMap P R I K)
            (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom c)) (hj' K)
      refine h1.trans (heq_of_eq ?_)
      change (VA.zerothMap j K).hom
        ((HomologicalComplex.homologyMap ((phi φ hs R hP hQ).app K) 0).hom _) = _
      rw [harg]
    have hval := hval_fib P.boundary Q.boundary hbd _ _ hval_heq
    have cross := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural (R := R) uP.leibniz
      y (0 : GA.E P.lab (Finset.univ \ I)) y'
      (0 : GA.E Q.lab (Finset.univ \ φ.intervalEmb I)) (regMap φ I)
      (obsMapC (finC φ I)) hmY (obsMapC_mapsTo (finC φ I)) hfg
      (GA.regDim P I) (GA.dimE P.lab (Finset.univ \ I))
      ((eqToHom (GA.chartLine_of_not_bd P I y hy R)).hom
        (eP I x y p
          ((VA.valueAt O P.boundary K x hx).hom
            ((VA.zerothMap j' K).hom
              ((VA.relVertexClass P R hP I K
                  (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) hN).hom
                ((HomologicalComplex.homologyMap (VA.sliceChainMap P R I K)
                  (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom c)))) w)) v
    refine Eq.trans ?_ cross.symm
    have fr := hframes I x y p p' hy hy'
      ((VA.valueAt O P.boundary K x hx).hom
        ((VA.zerothMap j' K).hom
          ((VA.relVertexClass P R hP I K
              (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) hN).hom
            ((HomologicalComplex.homologyMap (VA.sliceChainMap P R I K)
              (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom c)))) w hmY
    have hvq : v'' = HA.pointMap R
        (0 : GA.E P.lab (Finset.univ \ I))
        (0 : GA.E Q.lab (Finset.univ \ φ.intervalEmb I))
        (GA.dimE P.lab (Finset.univ \ I)) (obsMapC (finC φ I))
        (obsMapC_mapsTo (finC φ I)) v :=
      eq_of_heq ((castL_heq _ hl _).trans (obsLineIso_heq (finC φ I) R v))
    refine congrArg₂ (fun a b => HA.pointCross R uP.leibniz y'
      (0 : GA.E Q.lab (Finset.univ \ φ.intervalEmb I))
      (GA.regDim P I) (GA.dimE P.lab (Finset.univ \ I)) (a ⊗ₜ[R] b)) ?_ hvq
    refine eq_of_heq ((castL_heq _ hk _).trans (HEq.trans ?_ fr))
    refine heq_of_eq (congrArg (fun s => (eqToHom (GA.chartLine_of_not_bd Q
      (φ.intervalEmb I) y' hy' R)).hom (eQ (φ.intervalEmb I) x y' p' s w')) ?_)
    exact hval.symm

end GeneralReindex

private def castKArrow {X R : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    (O : GA.OrientationSystem X R) {B₁ B₂ : Set X} (hB : B₁ = B₂) :
    HA.KArrow (VA.orientationComplex O B₂) (VA.orientationComplex O B₁) := by
  cases hB; exact HA.KArrow.id _

private def castCechEquiv {X R : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [CommRing R] (O : GA.OrientationSystem X R) {d : ℤ} {B₁ B₂ : Set X} (hB : B₁ = B₂) :
    HA.compactCechH (VA.orientationComplex O B₂) d ≃ₗ[R]
      HA.compactCechH (VA.orientationComplex O B₁) d := by
  cases hB; exact LinearEquiv.refl R _

/-- Given two atlases `A₁, A₂` on `X` with finite covering subatlases `T₁, T₂` whose restrictions
are isomorphic via `φ : AtlasMap (A₁.restrict T₁) (A₂.restrict T₂)` preserving frames, any
`v₂` satisfying `VA.finiteFormula` on `(A₂, T₂)` gives (after boundary cast) `VA.finiteFormula`
on `(A₁, T₁)`. -/
theorem finiteFormula_of_atlasMap
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂] {d : ℤ}
    (A₁ : GA.Atlas X ι₁ d) (A₂ : GA.Atlas X ι₂ d)
    (T₁ : Finset ι₁) (hT₁ : GA.CoversBy A₁ (↑T₁ : Set ι₁))
    (hv₁ : GA.RestrictionValid A₁ (↑T₁ : Set ι₁))
    (T₂ : Finset ι₂) (hT₂ : GA.CoversBy A₂ (↑T₂ : Set ι₂))
    (hv₂ : GA.RestrictionValid A₂ (↑T₂ : Set ι₂))
    (φ : AtlasMap (A₁.restrict (↑T₁ : Set ι₁) hv₁) (A₂.restrict (↑T₂ : Set ι₂) hv₂))
    (hs : SuppIff φ) (hinv : DeformInverse φ)
    (hbd : A₁.boundary = A₂.boundary)
    (hregOpen : ∀ I, IsOpenEmbedding (regMap φ I))
    (hfoot : ∀ (I : Finset ↥(↑T₁ : Set ι₁)) (x : X)
      (y : (A₁.restrict (↑T₁ : Set ι₁) hv₁).Regular I),
      GA.Foot (A₁.restrict (↑T₁ : Set ι₁) hv₁).transitions ∅ I y.val
        ((A₁.restrict (↑T₁ : Set ι₁) hv₁).base x) →
        GA.Foot (A₂.restrict (↑T₂ : Set ι₂) hv₂).transitions ∅ (φ.intervalEmb I)
          (regMap φ I y).val ((A₂.restrict (↑T₂ : Set ι₂) hv₂).base x))
    (hnotbd : ∀ (I : Finset ↥(↑T₁ : Set ι₁)) (y : (A₁.restrict (↑T₁ : Set ι₁) hv₁).Regular I),
      y.val ∉ (A₁.restrict (↑T₁ : Set ι₁) hv₁).charts.bd I →
        (regMap φ I y).val ∉ (A₂.restrict (↑T₂ : Set ι₂) hv₂).charts.bd (φ.intervalEmb I))
    (R : Type) [CommRing R] (h₁ : GA.UnitsAt A₁.lab R) (h₂ : GA.UnitsAt A₂.lab R)
    (O : GA.OrientationSystem X R)
    (e₁ : GA.OrientationIdentification A₁ R O) (e₂ : GA.OrientationIdentification A₂ R O)
    (hframes : ∀ (I : Finset ↥(↑T₁ : Set ι₁)) (x : X)
      (y : (A₁.restrict (↑T₁ : Set ι₁) hv₁).Regular I)
      (p : GA.Foot (A₁.restrict (↑T₁ : Set ι₁) hv₁).transitions ∅ I y.val
        ((A₁.restrict (↑T₁ : Set ι₁) hv₁).base x))
      (p' : GA.Foot (A₂.restrict (↑T₂ : Set ι₂) hv₂).transitions ∅ (φ.intervalEmb I)
        (regMap φ I y).val ((A₂.restrict (↑T₂ : Set ι₂) hv₂).base x))
      (hy : y.val ∉ (A₁.restrict (↑T₁ : Set ι₁) hv₁).charts.bd I)
      (hy' : (regMap φ I y).val ∉ (A₂.restrict (↑T₂ : Set ι₂) hv₂).charts.bd (φ.intervalEmb I))
      (s : O.fiber x) (w : GA.ObsLine (A₁.restrict (↑T₁ : Set ι₁) hv₁).lab I R)
      (hmY : Set.MapsTo (regMap φ I) {y}ᶜ {regMap φ I y}ᶜ),
      HEq ((eqToHom (GA.chartLine_of_not_bd (A₂.restrict (↑T₂ : Set ι₂) hv₂) (φ.intervalEmb I)
            (regMap φ I y) hy' R)).hom
            (VA.restrictFrames A₂ (↑T₂ : Set ι₂) hv₂ R O e₂ (φ.intervalEmb I) x
              (regMap φ I y) p' s ((obsLineIso (finI φ I) R).hom w)))
          (HA.pointMap R y (regMap φ I y)
            (GA.regDim (A₁.restrict (↑T₁ : Set ι₁) hv₁) I) (regMap φ I) hmY
            ((eqToHom (GA.chartLine_of_not_bd (A₁.restrict (↑T₁ : Set ι₁) hv₁) I y hy R)).hom
              (VA.restrictFrames A₁ (↑T₁ : Set ι₁) hv₁ R O e₁ I x y p s w))))
    (v₁ : HA.compactCechH (VA.orientationComplex O A₁.boundary) d →ₗ[R] R)
    (v₂ : HA.compactCechH (VA.orientationComplex O A₂.boundary) d →ₗ[R] R)
    (hvEq : HEq v₁ v₂)
    (hfin₂ : VA.finiteFormula A₂ R h₂ O e₂ T₂ hT₂ v₂) :
    VA.finiteFormula A₁ R h₁ O e₁ T₁ hT₁ v₁ := by
  obtain ⟨hv₂', uQ, jQ, cQ, τQ, hjQ, sqQ, hτQ, hv₂_eq⟩ := hfin₂
  have hP : GA.UnitsAt (A₁.restrict (↑T₁ : Set ι₁) hv₁).lab R :=
    VA.unitsAt_restrict A₁ (↑T₁ : Set ι₁) hv₁ R h₁
  have hQ : GA.UnitsAt (A₂.restrict (↑T₂ : Set ι₂) hv₂).lab R :=
    VA.unitsAt_restrict A₂ (↑T₂ : Set ι₂) hv₂ R h₂
  have uP := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
    _ X d (A₁.restrict (↑T₁ : Set ι₁) hv₁) R
  haveI := phi_isIso φ hs R hP hQ hinv (VA.fullSupport X)
  haveI : IsIso (HomologicalComplex.homologyMap
      ((phi φ hs R hP hQ).app (VA.fullSupport X)) d) :=
    inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R)
      (ComplexShape.up ℤ) d).map ((phi φ hs R hP hQ).app (VA.fullSupport X))))
  let castK : HA.KArrow (VA.orientationComplex O A₂.boundary)
      (VA.orientationComplex O A₁.boundary) :=
    castKArrow O hbd
  let jP : HA.KArrow (HA.degreeZero (VA.virtualRel (A₁.restrict (↑T₁ : Set ι₁) hv₁) R hP))
      (VA.orientationComplex O A₁.boundary) :=
    HA.KArrow.comp (HA.KArrow.comp (HA.CompactCech.zeroKMap (phi φ hs R hP hQ)) jQ) castK
  let eqCech : HA.compactCechH (VA.orientationComplex O A₂.boundary) d ≃ₗ[R]
      HA.compactCechH (VA.orientationComplex O A₁.boundary) d :=
    castCechEquiv O hbd
  let Iiso := (asIso (HomologicalComplex.homologyMap
    ((phi φ hs R hP hQ).app (VA.fullSupport X)) d)).toLinearEquiv
  let cP := Iiso.trans (cQ.trans eqCech)
  let τP := τQ ∘ₗ (HomologicalComplex.homologyMap (vectorTransport (finU φ) R) 0).hom
  refine ⟨hv₁, uP, jP, cP, τP, ?_, ?_, ?_, ?_⟩
  · refine formula_of_atlasMap φ hs hinv R hP hQ O hbd hregOpen hfoot hnotbd
      (VA.restrictFrames A₁ (↑T₁ : Set ι₁) hv₁ R O e₁)
      (VA.restrictFrames A₂ (↑T₂ : Set ι₂) hv₂ R O e₂) hframes uQ uP jQ hjQ jP ?_
    intro K
    have hcomp := zerothMap_comp_apply_gen φ hs R hP hQ O jQ K
    have hcast_j : ∀ (B₁ B₂ : Set X) (hB : B₁ = B₂)
        (j₀ : HA.KArrow (HA.degreeZero (VA.virtualRel (A₁.restrict (↑T₁ : Set ι₁) hv₁) R hP))
          (VA.orientationComplex O B₂)),
        HEq (VA.zerothMap (HA.KArrow.comp j₀ (castKArrow O hB)) K)
          (VA.zerothMap j₀ K) := by
      rintro B₁ _ rfl j₀
      exact heq_of_eq (by
        unfold VA.zerothMap HA.KArrow.comp castKArrow HA.KArrow.id
        simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id])
    exact (hcast_j A₁.boundary A₂.boundary hbd _).trans (heq_of_eq hcomp)
  · have sq1 := comparisonSquare_transport (phi φ hs R hP hQ) (phiInv φ hs R hP hQ hinv)
      (phi_phiInv φ hs R hP hQ hinv) (phiInv_phi φ hs R hP hQ hinv) jQ d cQ sqQ (Iiso.trans cQ)
      (fun _ => rfl)
    have hsq_cast : ∀ (B₁ B₂ : Set X) (hB : B₁ = B₂)
        (j₀ : HA.KArrow (HA.degreeZero (VA.virtualRel (A₁.restrict (↑T₁ : Set ι₁) hv₁) R hP))
          (VA.orientationComplex O B₂))
        (c₀ : ((VA.virtualRel (A₁.restrict (↑T₁ : Set ι₁) hv₁) R hP).obj
          (VA.fullSupport X)).homology d ≃ₗ[R]
          HA.compactCechH (VA.orientationComplex O B₂) d),
        VA.comparisonSquare (VA.virtualRel (A₁.restrict (↑T₁ : Set ι₁) hv₁) R hP)
          (VA.orientationComplex O B₂) j₀ d c₀ →
        VA.comparisonSquare (VA.virtualRel (A₁.restrict (↑T₁ : Set ι₁) hv₁) R hP)
          (VA.orientationComplex O B₁)
          (HA.KArrow.comp j₀ (castKArrow O hB)) d
          (c₀.trans (castCechEquiv O hB)) := by
      rintro B₁ _ rfl j₀ c₀ hsq z
      obtain ⟨w, hw1, hw2⟩ := hsq z
      refine ⟨w, hw1, ?_⟩
      change HA.coefficient (HA.KArrow.comp j₀ (HA.KArrow.id _)) d w = c₀ z
      have hkid : HA.KArrow.comp j₀ (HA.KArrow.id _) = j₀ := by
        refine HA.KArrow.ext _ _ fun K => Category.comp_id _
      rw [hkid]
      exact hw2
    exact hsq_cast A₁.boundary A₂.boundary hbd _ _ sq1
  · exact obstructionTrace_natural φ R τQ hτQ
  · have hcast_v : ∀ (B₁ B₂ : Set X) (hB : B₁ = B₂)
        (v₁' : HA.compactCechH (VA.orientationComplex O B₁) d →ₗ[R] R)
        (v₂' : HA.compactCechH (VA.orientationComplex O B₂) d →ₗ[R] R)
        (c₀ : ((VA.virtualRel (A₁.restrict (↑T₁ : Set ι₁) hv₁) R hP).obj
          (VA.fullSupport X)).homology d ≃ₗ[R]
          HA.compactCechH (VA.orientationComplex O B₂) d)
        (cQ' : ((VA.virtualRel (A₂.restrict (↑T₂ : Set ι₂) hv₂) R hQ).obj
          (VA.fullSupport X)).homology d ≃ₗ[R]
          HA.compactCechH (VA.orientationComplex O B₂) d),
        HEq v₁' v₂' →
        (∀ z, c₀ z = cQ' (Iiso z)) →
        v₂' = VA.evaluateCycle cQ' (VA.virtualPushClass (A₂.restrict (↑T₂ : Set ι₂) hv₂) R hQ) τQ →
        v₁' = VA.evaluateCycle (c₀.trans (castCechEquiv O hB))
          (VA.virtualPushClass (A₁.restrict (↑T₁ : Set ι₁) hv₁) R hP) τP := by
      rintro B₁ _ rfl v₁' v₂' c₀ cQ' hv' hc₀ hv₂'
      obtain rfl := eq_of_heq hv'
      rw [hv₂']
      apply LinearMap.ext
      intro z
      have hsymm : c₀.symm z = Iiso.symm (cQ'.symm z) := by
        apply c₀.injective
        rw [c₀.apply_symm_apply, hc₀, Iiso.apply_symm_apply, cQ'.apply_symm_apply]
      change τQ (VA.virtualPushClass (A₂.restrict (↑T₂ : Set ι₂) hv₂) R hQ (cQ'.symm z)) =
        τP (VA.virtualPushClass (A₁.restrict (↑T₁ : Set ι₁) hv₁) R hP (c₀.symm z))
      rw [hsymm]
      have n := virtualPushClass_natural φ hs R hP hQ (Iiso.symm (cQ'.symm z))
      exact congrArg τQ ((congrArg (VA.virtualPushClass (A₂.restrict (↑T₂ : Set ι₂) hv₂) R hQ)
        (Iiso.apply_symm_apply (cQ'.symm z)).symm).trans n)
    exact hcast_v A₁.boundary A₂.boundary hbd v₁ v₂ (Iiso.trans cQ) cQ hvEq (fun _ => rfl) hv₂_eq

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end

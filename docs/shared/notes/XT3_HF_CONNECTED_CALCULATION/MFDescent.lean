import Mathlib
import ImplicitAtlas.Specs.Full.HF.AugmentedMFResolution
import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Main
import ImplicitAtlas.Impl.Full.FA.DiagonalUnit.Unit
import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Coefficients

/-!
# Connected Calculation · Augmented MF Resolution Descent (Pardon §§8.7.4, 7.7)

Proves `ImplicitAtlas.Full.HF.HF08MFDescentStatement` (Pardon §8.7.4 with §7.7:
Definition 7.7.3, Proposition 7.7.4, Lemma 7.7.5, Definition 7.7.6, Remark 8.7.12)
together with `FA.DegenerateEdgesTrivial` for the descended diagram:

1. Uniqueness and section-retraction naturality of `EQ.SimplexFrame.IsComparison`
   between singular chains and the augmented MF pair model of (8.7.24).
2. Vanishing of the MF boundary complex on an atlas with empty boundary, and
   construction of a closed virtual chain lifting the MF fundamental cycle via the
   regular section at `I = J = ∅` and `MFAugmentedResolutionCell.normalized`.
3. `isUnit_mf_diag`: the diagonal MF coefficient over a degenerate edge is a unit
   (using `FA.DiagonalUnit.unit_of_fundamental` and `FA.DiagonalUnit.cone_generates`).
4. `mf_coef_relation`: (7.6.1) for `EQ.mfCoefficient` on any `MFAugmentedResolutionCell`,
   yielding `mf_degenerateDiagonalUnit` (diagonal coefficient equals `1` on loops).
5. `hf08MFDescentStatement_proved`: existence and unique-up-to-unique-isomorphism
   descent of the MF nerve diagram `Ht` along `π : mfResolutionSemiBase F → Z`,
   plus `hf08MFDescent_degenerateEdgesTrivial` for continuation invariance.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.DgModule
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.DiagonalUnit
open ImplicitAtlas.Full.FA.DescentAlgebra
open ImplicitAtlas.Full.FA.TwistedRelations

/-! ### Section 1: `SimplexFrame.IsComparison` uniqueness and section naturality -/

section Comparison

variable {I A : Type} {Y : MFSet I}

/-- `SimplexFrame.IsImage` determines the augmented chain uniquely. -/
theorem isImage_unique (F : SimplexFrame Y) {S : Type} [TopologicalSpace S]
    (n : ℕ) (σ : VA.SingularIndex S n) {c₁ c₂ : augmentedChain Y A S n}
    (h₁ : F.IsImage n σ c₁) (h₂ : F.IsImage n σ c₂) : c₁ = c₂ := by
  obtain ⟨f₁, hn₁, hf₁, rfl⟩ := h₁
  obtain ⟨f₂, hn₂, hf₂, rfl⟩ := h₂
  have hf : f₁ = f₂ := ContinuousMap.ext fun m => (hf₁ m).trans (hf₂ m).symm
  subst hf
  rfl

/-- `SimplexFrame.IsComparison` determines the chain map uniquely. -/
theorem isComparison_unique (F : SimplexFrame Y) {S : Type} [TopologicalSpace S]
    {T : Set S} {R : Type} [CommRing R] (M : MFPairModel Y A T R)
    {g₁ g₂ : HA.singularPair R T ⟶ M.C}
    (h₁ : F.IsComparison M g₁) (h₂ : F.IsComparison M g₂) : g₁ = g₂ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := VA.pairProj_surjective R T n y
  induction x using Finsupp.induction_linear with
  | h0 =>
    simp only [map_zero]
  | hadd x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]
  | hsingle σ r =>
    have hsingle : Finsupp.single σ r = r • Finsupp.single σ (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, map_smul, map_smul]
    congr 1
    obtain ⟨c₁, hi₁, hg₁⟩ := h₁ n σ
    obtain ⟨c₂, hi₂, hg₂⟩ := h₂ n σ
    have hc : c₁ = c₂ := isImage_unique F n σ hi₁ hi₂
    apply (M.rep n).injective
    rw [hg₁, hg₂, hc]

/-- Postcomposition along a left-invertible continuous map commutes with `SimplexFrame.IsImage`. -/
theorem isImage_postcompose_of_retract (F : SimplexFrame Y)
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    (h₁ : C(S, V)) (h₂ : C(V, S)) (hret : ∀ x, h₂ (h₁ x) = x)
    (n : ℕ) (σ : VA.SingularIndex S n) {c' : augmentedChain Y A V n}
    (hc' : F.IsImage n
      ((TopCat.toSSet.map (X := TopCat.of S) (Y := TopCat.of V) h₁).app
        (Opposite.op (SimplexCategory.mk n)) σ) c') :
    F.IsImage n σ (mfPostcompose Y A h₂ n c') := by
  obtain ⟨f', hn, hf', rfl⟩ := hc'
  refine ⟨h₂.comp f', hn, fun m => ?_, ?_⟩
  · change h₂ (f' m) = _
    rw [hf' m]
    exact hret _
  · have hf'_eq : ∀ m, f' m = h₁ ((h₂.comp f') m) := fun m => by
      change f' m = h₁ (h₂ (f' m))
      rw [hf' m]
      exact congrArg h₁ (hret _).symm
    have hmpV : mfPush V F.map n
        (DirectSum.lof ℤ (MFGen F.model.toFaceIndex V n) (fun p => MFOr F.model.toFaceIndex p.1.1)
          ⟨⟨n, f'⟩, hn⟩ (F.orient n)) =
        mfPushGen V F.map n ⟨⟨n, f'⟩, hn⟩ (F.orient n) := by
      unfold mfPush
      exact DirectSum.toModule_lof _ _ _
    have hmpS : mfPush S F.map n
        (DirectSum.lof ℤ (MFGen F.model.toFaceIndex S n) (fun p => MFOr F.model.toFaceIndex p.1.1)
          ⟨⟨n, h₂.comp f'⟩, hn⟩ (F.orient n)) =
        mfPushGen S F.map n ⟨⟨n, h₂.comp f'⟩, hn⟩ (F.orient n) := by
      unfold mfPush
      exact DirectSum.toModule_lof _ _ _
    rw [hmpV, hmpS]
    unfold mfPushGen
    have hcont_iff :
        (Continuous (⇑f' ∘ (F.map.cellMap n).symm) ∧
          (Y.toFaceIndex.obj (F.map.toFun n)).topDim = n) ↔
        (Continuous (⇑(h₂.comp f') ∘ (F.map.cellMap n).symm) ∧
          (Y.toFaceIndex.obj (F.map.toFun n)).topDim = n) := by
      constructor
      · rintro ⟨hc, hd⟩
        exact ⟨h₂.continuous.comp hc, hd⟩
      · rintro ⟨hc, hd⟩
        have hfun : (⇑f' ∘ (F.map.cellMap n).symm) = ⇑h₁ ∘ (⇑(h₂.comp f') ∘ (F.map.cellMap n).symm) := by
          funext z
          exact hf'_eq _
        rw [hfun]
        exact ⟨h₁.continuous.comp hc, hd⟩
    by_cases hcond : Continuous (⇑f' ∘ (F.map.cellMap n).symm) ∧
        (Y.toFaceIndex.obj (F.map.toFun n)).topDim = n
    · rw [dif_pos hcond, dif_pos (hcont_iff.mp hcond)]
      dsimp only [LinearMap.comp_apply, augZero, mfPostcompose]
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
      rfl
    · rw [dif_neg hcond, dif_neg (mt hcont_iff.mpr hcond)]
      simp only [LinearMap.zero_apply, map_zero]

/-- Pulling back along a section and pushing forward along an `Induced` retraction preserves
`SimplexFrame.IsComparison`. -/
theorem isComparison_section_retract (F : SimplexFrame Y)
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    {T : Set S} {U : Set V} {R : Type} [CommRing R]
    (h₁ : C(S, V)) (hh₁ : Set.MapsTo h₁ T U)
    (h₂ : C(V, S)) (hret : ∀ x, h₂ (h₁ x) = x)
    (M : MFPairModel Y A U R) (N : MFPairModel Y A T R)
    {ι : HA.singularPair R U ⟶ M.C} (hι : F.IsComparison M ι)
    {φ : M.C ⟶ N.C} (hφ : M.Induced N h₂ φ) :
    F.IsComparison N (HA.pairMap R T U h₁ hh₁ ≫ ι ≫ φ) := by
  intro n σ
  let σ' : VA.SingularIndex V n :=
    (TopCat.toSSet.map (X := TopCat.of S) (Y := TopCat.of V) h₁).app
      (Opposite.op (SimplexCategory.mk n)) σ
  obtain ⟨c', hc', hι'⟩ := hι n σ'
  refine ⟨mfPostcompose Y A h₂ n c', isImage_postcompose_of_retract F h₁ h₂ hret n σ hc', ?_⟩
  have hproj : ((HA.pairMap R T U h₁ hh₁).f n).hom
      (((HA.singularPairProj R T).f n).hom (Finsupp.single σ (1 : R))) =
      ((HA.singularPairProj R U).f n).hom (Finsupp.single σ' (1 : R)) := by
    have hp := congrArg (fun m => (m.f n).hom (Finsupp.single σ (1 : R)))
      (HA.pairMap_proj R T U h₁ hh₁)
    refine hp.trans ?_
    change ((HA.singularPairProj R U).f n).hom
      (Finsupp.mapDomain
        ((TopCat.toSSet.map (X := TopCat.of S) (Y := TopCat.of V) h₁).app
          (Opposite.op (SimplexCategory.mk n)))
        (Finsupp.single σ (1 : R))) =
      ((HA.singularPairProj R U).f n).hom (Finsupp.single σ' (1 : R))
    congr 1
    exact Finsupp.mapDomain_single
  change N.rep n ((φ.f n).hom ((ι.f n).hom (((HA.pairMap R T U h₁ hh₁).f n).hom
    (((HA.singularPairProj R T).f n).hom (Finsupp.single σ 1))))) = _
  rw [hproj]
  have hre : (ι.f n).hom (((HA.singularPairProj R U).f n).hom (Finsupp.single σ' 1)) =
      (M.rep n).symm ((1 : R) ⊗ₜ[ℤ] (Submodule.mkQ (mfPairSupported Y A U n)) c') := by
    rw [← hι', LinearEquiv.symm_apply_apply]
  rw [hre]
  exact hφ n 1 c'

end Comparison

/-! ### Section 2: General `backMap` composition and empty-boundary vanishing -/

section RegradeAndBoundary

/-- General composition of `backMap` with `VA.Offset.map`: recovers the regraded composite. -/
theorem backMap_comp_offsetMap {R : Type} [CommRing R] (d m : ℤ)
    {C D E : ChainComplex (ModuleCat.{0} R) ℕ} (g : D ⟶ C) (f : C ⟶ E) :
    backMap d m g ≫ VA.Offset.map d m f = (HA.regradeFunctor R m).map (g ≫ f) := by
  apply HomologicalComplex.Hom.ext
  funext q
  change backComponent d m g q ≫ VA.Offset.component d m f q =
    ((HA.regradeFunctor R m).map (g ≫ f)).f q
  by_cases hq : q ≤ m
  · unfold backComponent VA.Offset.component
    rw [dif_pos hq, dif_pos hq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hcomp : g.f (m - q).toNat ≫ f.f (m - q).toNat = (g ≫ f).f (m - q).toNat := rfl
    rw [reassoc_of% hcomp]
    have hgr : ((HA.regradeFunctor R m).map (g ≫ f)).f q =
        (D.extendXIso (chainIndex m) (VA.Offset.targetEq m hq)).hom ≫
          (g ≫ f).f (m - q).toNat ≫
            (E.extendXIso (chainIndex m) (VA.Offset.targetEq m hq)).inv :=
      HomologicalComplex.extendMap_f (g ≫ f) (chainIndex m) (VA.Offset.targetEq m hq)
    exact hgr.symm
  · exact (HA.regrade_isZero_of_lt R m q D (by omega)).eq_of_src _ _

/-- When the relative subspace `T` is `Set.univ`, `mfPairSupported` is `⊤`. -/
theorem mfPairSupported_univ {I A S : Type} [TopologicalSpace S] (Y : MFSet I) (n : ℕ) :
    mfPairSupported Y A (Set.univ : Set S) n = ⊤ := by
  rw [eq_top_iff]
  intro x _
  induction x using DirectSum.induction_on with
  | H_zero => exact zero_mem _
  | H_basic g a =>
    exact Submodule.subset_span ⟨g, a, Set.subset_univ _, rfl⟩
  | H_plus u v hu hv => exact add_mem (hu trivial) (hv trivial)

/-- An `MFPairModel` with `T = Set.univ` has subsingleton chain modules in all degrees. -/
theorem subsingleton_mfPairModel_of_eq_univ {I A S : Type} [TopologicalSpace S]
    {Y : MFSet I} {T : Set S} {R : Type} [CommRing R]
    (M : MFPairModel Y A T R) (hT : T = Set.univ) (n : ℕ) :
    Subsingleton (M.C.X n) := by
  subst hT
  have hsup : mfPairSupported Y A (Set.univ : Set S) n = ⊤ := mfPairSupported_univ Y n
  haveI : Subsingleton (augmentedChain Y A S n ⧸ mfPairSupported Y A (Set.univ : Set S) n) :=
    ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | H x =>
      induction b using Submodule.Quotient.induction_on with | H y =>
      rw [Submodule.Quotient.eq, hsup]
      trivial⟩
  haveI : Subsingleton (R ⊗[ℤ] (augmentedChain Y A S n ⧸ mfPairSupported Y A (Set.univ : Set S) n)) :=
    ⟨fun a b => by
      have hz : ∀ x : R ⊗[ℤ] (augmentedChain Y A S n ⧸ mfPairSupported Y A (Set.univ : Set S) n),
          x = 0 := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => rfl
        | tmul r y =>
          rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
        | add u v hu hv => rw [hu, hv, add_zero]
      exact (hz a).trans (hz b).symm⟩
  exact (M.rep n).toEquiv.subsingleton

/-- If `C` is subsingleton in all degrees, then `VA.fixedChains` is subsingleton in all degrees. -/
theorem subsingleton_fixedChains {ι : Type} [DecidableEq ι] {R : Type} [CommRing R]
    (L : GA.Labels.{0, 0} ι) (U : Finset ι)
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (act : GA.Gamma L U → (C ⟶ C))
    (hC : ∀ n, Subsingleton (C.X n)) (n : ℕ) :
    Subsingleton ((VA.fixedChains R L U C act).X n) := by
  haveI : Subsingleton (C.X n) := hC n
  haveI : Subsingleton (C.X n ⊗[R] Module.Dual R (GA.ObsLine L U R)) :=
    ⟨fun a b => by
      have hz : ∀ x : C.X n ⊗[R] Module.Dual R (GA.ObsLine L U R), x = 0 := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => rfl
        | tmul c l => rw [Subsingleton.elim c 0, TensorProduct.zero_tmul]
        | add u v hu hv => rw [hu, hv, add_zero]
      exact (hz a).trans (hz b).symm⟩
  exact ⟨fun a b => VA.fixedVal_injective R L U C act n (Subsingleton.elim _ _)⟩

/-- If `D` is subsingleton in all degrees, then `(HA.regradeFunctor R col).obj D` is subsingleton
in all degrees. -/
theorem subsingleton_regrade {R : Type} [CommRing R] (col : ℤ)
    (D : ChainComplex (ModuleCat.{0} R) ℕ) (hD : ∀ n, Subsingleton (D.X n)) (q : ℤ) :
    Subsingleton (((HA.regradeFunctor R col).obj D).X q) := by
  by_cases hq : q ≤ col
  · have e := D.extendXIso (chainIndex col) (VA.Offset.targetEq col hq)
    haveI : Subsingleton (D.X (col - q).toNat) := hD _
    exact ⟨fun a b => by
      have h1 : e.inv.hom (e.hom.hom a) = a := congrArg (fun m => m.hom a) e.hom_inv_id
      have h2 : e.inv.hom (e.hom.hom b) = b := congrArg (fun m => m.hom b) e.hom_inv_id
      rw [← h1, ← h2, Subsingleton.elim (e.hom.hom a) (e.hom.hom b)]⟩
  · exact subsingleton_of_isZeroM (HA.regrade_isZero_of_lt R col q D (by omega))

/-- On an atlas with empty boundary, `MFAtlasAssembly.virtualBd` is subsingleton in every degree. -/
theorem subsingleton_mfVirtualBd {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d)
    {I Jdx R : Type} [CommRing R] {Y : MFSet I} {units : GA.UnitsAt B.lab R}
    (M : MFAtlasAssembly B Y Jdx R units) (hbd : ∀ J, B.charts.bd J = ∅) (q : ℤ) :
    Subsingleton ((HA.totalDiagram M.bdDiag).X q) := by
  refine subsingleton_flagSum M.bdDiag (fun U V hUV n => ?_) q
  refine subsingleton_of_cxIso (M.bdIso U V hUV) n ?_
  refine subsingleton_regrade _ _ (fun k => subsingleton_fixedChains _ _ _ _ (fun m => ?_) k) n
  refine subsingleton_mfPairModel_of_eq_univ (M.term U V).bd ?_ m
  have hempty : VA.boundarySupport B U V (VA.fullSupport X) = ∅ := by
    refine Set.eq_empty_of_forall_not_mem fun p _ => ?_
    have hp := p.2
    rw [VA.mem_boundaryPart, hbd] at hp
    exact Set.not_mem_empty _ hp
  rw [hempty, Set.compl_empty]

/-- Abstract virtual lift for the MF model: given a regular point `x₀ ∈ B.charts.reg ∅` and a
comparison frame `Ffr` reconciling `ι_rel` on the `∅` deformation space with `ι_obs` on the
obstruction vector space, every closed `VectorCycle V` lifts to a closed degree-`d` virtual chain
whose `lp.push` equals the regraded `ι_obs` image of `V`. -/
theorem exists_mf_virtual_lift
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d)
    {I Jdx R : Type} [CommRing R] {Y : MFSet I} {units : GA.UnitsAt B.lab R}
    (M : MFAtlasAssembly B Y Jdx R units)
    (O : MFObstructionModel Y Jdx R B.lab Finset.univ)
    (lp : MFLocalPush M O)
    (x₀ : B.charts.space ∅) (hx₀ : x₀ ∈ B.charts.reg ∅)
    (Ffr : SimplexFrame Y)
    (V : VectorCycle R B.lab Finset.univ)
    (ι_obs : VA.vectorPair R B.lab Finset.univ ⟶ O.raw.C)
    (hι_obs : ∀ g, VA.vectorAction R B.lab Finset.univ g ≫ ι_obs = ι_obs ≫ O.act g)
    (hcmp_obs : Ffr.IsComparison O.raw ι_obs)
    (ι_rel : HA.singularPair R (VA.supp B ∅ ∅ (VA.fullSupport X))ᶜ ⟶ (M.term ∅ ∅).rel.C)
    (hι_rel : ∀ g, VA.deformChainAct B R ∅ ∅ (VA.fullSupport X) g ≫ ι_rel =
      ι_rel ≫ (M.term ∅ ∅).act g)
    (hcmp_rel : Ffr.IsComparison (M.term ∅ ∅).rel ι_rel) :
    ∃ z : (HA.totalDiagram M.relDiag).X (d + 0),
      ((HA.totalDiagram M.relDiag).d (d + 0) (d + 1)).hom z = 0 ∧
      (lp.push.f 0).hom z =
        (((HA.regradeFunctor R (GA.dimE B.lab Finset.univ : ℤ)).map
          (VA.fixedMap R B.lab Finset.univ _ (VA.vectorAction R B.lab Finset.univ) _
            O.act ι_obs hι_obs)).f 0).hom V.val := by
  have hsec_eq : rawSec B R x₀ hx₀ ≫ ι_rel ≫ lp.raw ∅ = ι_obs := by
    refine isComparison_unique Ffr O.raw ?_ hcmp_obs
    exact isComparison_section_retract Ffr
      (secMapPoint B x₀ hx₀) (secMapPoint_mapsTo B x₀ hx₀)
      (VA.obstructionProj B ∅ ∅) (fun _ => rfl)
      (M.term ∅ ∅).rel O.raw hcmp_rel (lp.raw_eq ∅)
  have hsec_equiv : ∀ g : GA.Gamma B.lab Finset.univ,
      VA.vectorAction R B.lab Finset.univ g ≫ (rawSec B R x₀ hx₀ ≫ ι_rel) =
        (rawSec B R x₀ hx₀ ≫ ι_rel) ≫ (M.term ∅ ∅).act g := fun g => by
    rw [← Category.assoc, rawSec_equivariant B R x₀ hx₀ g, Category.assoc, hι_rel g, ← Category.assoc]
  let secMF : VA.vectorChains R B.lab Finset.univ ⟶
      VA.fixedChains R B.lab Finset.univ (M.term ∅ ∅).rel.C (M.term ∅ ∅).act :=
    VA.fixedMap R B.lab Finset.univ _ (VA.vectorAction R B.lab Finset.univ) _
      (M.term ∅ ∅).act (rawSec B R x₀ hx₀ ≫ ι_rel) hsec_equiv
  have hsecMF_push :
      secMF ≫ VA.fixedMap R B.lab Finset.univ (M.term ∅ ∅).rel.C (M.term ∅ ∅).act
          O.raw.C O.act (lp.raw ∅) (lp.equiv ∅) =
      VA.fixedMap R B.lab Finset.univ _ (VA.vectorAction R B.lab Finset.univ) _
        O.act ι_obs hι_obs := by
    dsimp only [secMF]
    rw [VA.fixedMap_comp]
    apply VA.RelativePartial.fixedCongr
    rw [Category.assoc]
    exact hsec_eq
  let mtop : ℤ := (GA.dimE B.lab Finset.univ : ℤ)
  let Ssec : (HA.regradeFunctor R mtop).obj (VA.vectorChains R B.lab Finset.univ) ⟶
      VA.Offset.translate d ((M.term ∅ ∅).relCx) := backMap d mtop secMF
  let y₀ : (VA.Offset.translate d ((M.term ∅ ∅).relCx)).X 0 := (Ssec.f 0).hom V.val
  have hdy₀ : ((VA.Offset.translate d ((M.term ∅ ∅).relCx)).d 0 1).hom y₀ = 0 := by
    have h := congrArg (fun m => m.hom V.val) (Ssec.comm 0 1)
    change ((VA.Offset.translate d _).d 0 1).hom y₀ =
      (Ssec.f 1).hom (((VA.vectorMinus R B.lab Finset.univ).d 0 1).hom V.val) at h
    rw [h, V.closed, map_zero]
  let Tvert : VA.Offset.translate d ((M.term ∅ ∅).relCx) ⟶
      VA.Offset.translate d (HA.totalDiagram M.relDiag) :=
    VA.Offset.translateMap d ((M.relIso ∅ ∅ le_rfl).inv ≫ HA.vertexIncl M.relDiag ∅)
  refine ⟨(Tvert.f 0).hom y₀, ?_, ?_⟩
  · have h : ((VA.Offset.translate d (HA.totalDiagram M.relDiag)).d 0 1).hom ((Tvert.f 0).hom y₀) =
        (Tvert.f 1).hom (((VA.Offset.translate d ((M.term ∅ ∅).relCx)).d 0 1).hom y₀) :=
      congrArg (fun m => m.hom y₀) (Tvert.comm 0 1)
    rw [hdy₀, map_zero] at h
    exact h
  · have hcomp : Ssec ≫ Tvert ≫ lp.push =
        (HA.regradeFunctor R mtop).map
          (VA.fixedMap R B.lab Finset.univ _ (VA.vectorAction R B.lab Finset.univ) _
            O.act ι_obs hι_obs) := by
      have htv : Tvert =
          VA.Offset.translateMap d (M.relIso ∅ ∅ le_rfl).inv ≫
          VA.Offset.translateMap d (HA.vertexIncl M.relDiag ∅) := rfl
      rw [htv, Category.assoc, lp.vertex_eq ∅, VA.transitionWeight_self, one_smul]
      have hcancel :
          VA.Offset.translateMap d (M.relIso ∅ ∅ le_rfl).inv ≫
          VA.Offset.translateMap d (M.relIso ∅ ∅ le_rfl).hom = 𝟙 _ := by
        have hc : ∀ {C₁ C₂ C₃ : HA.ComplexOf R} (f₁ : C₁ ⟶ C₂) (f₂ : C₂ ⟶ C₃),
            VA.Offset.translateMap d f₁ ≫ VA.Offset.translateMap d f₂ =
              VA.Offset.translateMap d (f₁ ≫ f₂) := fun _ _ => rfl
        rw [hc, Iso.inv_hom_id]
        rfl
      rw [← Category.assoc, ← Category.assoc, Category.assoc Ssec, hcancel, Category.comp_id]
      exact (backMap_comp_offsetMap d mtop secMF _).trans (congrArg _ hsecMF_push)
    exact congrArg (fun m => (m.f 0).hom V.val) hcomp

/-- Pure homological diagram chase: lifting a closed degree-`dtop` chain `z` in `Crel`
through `relTermIso`, `vertexIncl`, `relIso`, `sStar`, `pushNat`, and `obsTermIso` yields a
closed degree-`0` chain `z0` in `relCx` with `sStar z0 = Ef`. -/
theorem exists_rel_lift_of_localPush
    {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]
    (top : S) {vdim codim dtop : ℤ} (hdim : dtop = vdim - codim)
    {relCx obsCx Crel Ocx : HA.ComplexOf R}
    (relDiag obsDiag : HA.Diagram R S)
    (relTermIso : relDiag.obj top top le_rfl ≅ shiftCx codim Crel)
    (obsTermIso : obsDiag.obj top top le_rfl ≅ Ocx)
    (relIso : relCx ≅ shiftCx (-vdim) (HA.totalDiagram relDiag))
    (obsIso : obsCx ≅ HA.totalDiagram obsDiag)
    (pushNat : HA.DiagramHom (shiftDiagram (-vdim) relDiag) obsDiag)
    (localPush : VA.Offset.translate dtop Crel ⟶ Ocx)
    (hpushNat : pushNat.app top top le_rfl =
      shiftMap relTermIso.hom (-vdim) ≫
        translateShift Crel vdim codim dtop hdim ≫
        localPush ≫ obsTermIso.inv)
    (sStar : relCx ⟶ obsCx)
    (hsStar : sStar ≫ obsIso.hom =
      relIso.hom ≫ totalUnshift (-vdim) relDiag ≫ HA.totalMap pushNat)
    (z : Crel.X (dtop + 0)) (hdz : (Crel.d (dtop + 0) (dtop + 1)).hom z = 0)
    (Ef : obsCx.X 0)
    (hEf : Ef = (obsIso.inv.f 0).hom
      (((HA.vertexIncl obsDiag top).f 0).hom
        ((obsTermIso.inv.f 0).hom ((localPush.f 0).hom z)))) :
    ∃ z0 : relCx.X 0, (relCx.d 0 1).hom z0 = 0 ∧ (sStar.f 0).hom z0 = Ef := by
  have e1 : dtop + 0 = 0 - -vdim - codim := by rw [hdim]; ring
  have e2 : dtop + 1 = 1 - -vdim - codim := by rw [hdim]; ring
  let x : Crel.X (0 - -vdim - codim) := (Crel.XIsoOfEq e1).hom.hom z
  have hdx : (Crel.d (0 - -vdim - codim) (1 - -vdim - codim)).hom x = 0 := by
    dsimp only [x]
    rw [xiso_d Crel e1 e2 z, hdz, map_zero]
  let x_obj : (relDiag.obj top top le_rfl).X (0 - -vdim) :=
    (relTermIso.inv.f (0 - -vdim)).hom x
  have hdx_obj : ((relDiag.obj top top le_rfl).d (0 - -vdim) (1 - -vdim)).hom x_obj = 0 := by
    have h := RegularMatrixCoefficient.comm_apply relTermIso.inv (0 - -vdim) (1 - -vdim) x
    change ((relDiag.obj top top le_rfl).d (0 - -vdim) (1 - -vdim)).hom x_obj =
      (relTermIso.inv.f (1 - -vdim)).hom
        ((Crel.d (0 - -vdim - codim) (1 - -vdim - codim)).hom x) at h
    rw [h, hdx, map_zero]
  let w : (HA.totalDiagram relDiag).X (0 - -vdim) :=
    ((HA.vertexIncl relDiag top).f (0 - -vdim)).hom x_obj
  have hdw : ((HA.totalDiagram relDiag).d (0 - -vdim) (1 - -vdim)).hom w = 0 := by
    have h := RegularMatrixCoefficient.comm_apply (HA.vertexIncl relDiag top) (0 - -vdim) (1 - -vdim) x_obj
    rw [h, hdx_obj, map_zero]
  let z0 : relCx.X 0 := (relIso.inv.f 0).hom w
  refine ⟨z0, ?_, ?_⟩
  · have h : (relCx.d 0 1).hom z0 =
        (relIso.inv.f 1).hom (((HA.totalDiagram relDiag).d (0 - -vdim) (1 - -vdim)).hom w) :=
      RegularMatrixCoefficient.comm_apply relIso.inv 0 1 w
    rw [h, hdw, map_zero]
  · have hobsinj : Function.Injective (obsIso.hom.f 0).hom := by
      intro a b hab
      have e : ∀ u : obsCx.X 0, (obsIso.inv.f 0).hom ((obsIso.hom.f 0).hom u) = u :=
        fun u => congrArg (fun m => (m.f 0).hom u) obsIso.hom_inv_id
      rw [← e a, ← e b, hab]
    apply hobsinj
    have h1 : (obsIso.hom.f 0).hom ((sStar.f 0).hom z0) =
        ((HA.totalMap pushNat).f 0).hom
          (((totalUnshift (-vdim) relDiag).f 0).hom ((relIso.hom.f 0).hom z0)) :=
      congrArg (fun m => (m.f 0).hom z0) hsStar
    have h2 : (relIso.hom.f 0).hom z0 = w :=
      congrArg (fun m => (m.f 0).hom w) relIso.inv_hom_id
    have h3 : ((totalUnshift (-vdim) relDiag).f 0).hom w =
        ((HA.vertexIncl (shiftDiagram (-vdim) relDiag) top).f 0).hom x_obj :=
      totalUnshift_vertexIncl (-vdim) relDiag top x_obj
    have h4 : ((HA.totalMap pushNat).f 0).hom
        (((HA.vertexIncl (shiftDiagram (-vdim) relDiag) top).f 0).hom x_obj) =
        ((HA.vertexIncl obsDiag top).f 0).hom (((pushNat.app top top le_rfl).f 0).hom x_obj) :=
      congrArg (fun m => (m.f 0).hom x_obj) (vertexIncl_totalMap pushNat top)
    have h5 : ((pushNat.app top top le_rfl).f 0).hom x_obj =
        (obsTermIso.inv.f 0).hom ((localPush.f 0).hom z) := by
      have hp := congrArg (fun m => (m.f 0).hom x_obj) hpushNat
      refine hp.trans ?_
      have hterm : ((shiftMap relTermIso.hom (-vdim)).f 0).hom x_obj = x :=
        congrArg (fun m => (m.f (0 - -vdim)).hom x) relTermIso.inv_hom_id
      change (obsTermIso.inv.f 0).hom
        ((localPush.f 0).hom
          (((translateShift Crel vdim codim dtop hdim).f 0).hom
            (((shiftMap relTermIso.hom (-vdim)).f 0).hom x_obj))) = _
      rw [hterm]
      have hts : ((translateShift Crel vdim codim dtop hdim).f 0).hom x = z := by
        change (Crel.XIsoOfEq e1.symm).hom.hom x = z
        exact xiso_xiso Crel e1 e1.symm z
      rw [hts]
    have h6 : (obsIso.hom.f 0).hom Ef =
        ((HA.vertexIncl obsDiag top).f 0).hom
          ((obsTermIso.inv.f 0).hom ((localPush.f 0).hom z)) := by
      rw [hEf]
      exact congrArg (fun m => (m.f 0).hom
        (((HA.vertexIncl obsDiag top).f 0).hom
          ((obsTermIso.inv.f 0).hom ((localPush.f 0).hom z)))) obsIso.inv_hom_id
    rw [h1, h2, h3, h4, h5, ← h6]

end RegradeAndBoundary

/-! ### Section 3: Empty-space vanishing and `isUnit_mf_diag` -/

section DiagonalUnitMF

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

/-- A flow triple with empty flow space has vanishing MF coefficient. -/
theorem mfCoefficient_eq_zero_of_isEmpty {n : ℕ}
    (ρ : MFAugmentedResolutionCell E A ω R n)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (hempty : IsEmpty ((ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.obj t)) :
    mfCoefficient ρ t = 0 := by
  have hQ : ¬ ρ.replacement.Q.Supp t := fun hQ => by
    obtain ⟨x⟩ := FModule.nonempty_of_supp _ t
      (ρ.obsSupp t ((ρ.replacement.supp t).mp hQ))
    exact isEmptyElim x
  have hzero : IsInitialObj (ρ.replacement.Q.obj t) := by
    by_contra h
    exact hQ (FModule.Supp.nonzero t h)
  obtain ⟨hI⟩ := hzero
  have hid : 𝟙 (ρ.replacement.Q.obj t) = 0 := hI.hom_ext _ _
  have hlam : ρ.lamTilde t = 0 := by
    have h := congrArg (fun f => (f.f (FreeResolution.cochainDegree t)).hom (ρ.lamTilde t)) hid
    simpa using h
  unfold mfCoefficient
  split
  · rw [hlam]
    simp
  · rfl

section DiagCell

variable (ρ : MFAugmentedResolutionCell E A ω R 1) (v : X.cell 0)
  (hf : ρ.toSemiMap.toHom.app (topStdSimplex 1) = degenerateSimplex X v 1)
  (hreg : DegenerateDiagonalRegular E A ω)

include hf hreg in
private theorem mf_lam_zero (T : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (h : (Generators.pullback ρ.toSemiMap.toHom P).action _ T.q <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ T.p) :
    ρ.lamSystem.chain T = 0 := by
  have hQ : ¬ ρ.replacement.Q.Supp T := fun hQ => by
    have hX : (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.Supp T :=
      ρ.obsSupp T ((ρ.replacement.supp T).mp hQ)
    have hne := FModule.nonempty_of_supp _ T hX
    rw [ρ.toResolutionAtlasData.pullback_fmodule] at hne
    change Nonempty (E.X.obj (T.along ρ.toSemiMap.toHom)) at hne
    have h1 := app_vertex ρ.toSemiMap.toHom v hf ((SemiBase.stdSimplex 1).vertex T.σ)
    have h2 := app_vertex ρ.toSemiMap.toHom v hf ((SemiBase.stdSimplex 1).lastVertex T.σ)
    have h3 := action_le_of_flow hreg v (T.along ρ.toSemiMap.toHom)
      (cast (congrArg P.gen h1) T.p) (cast (congrArg P.gen h2) T.q)
      (app_deg ρ.toSemiMap.toHom v hf T.σ)
      ((cast_heq _ _ : HEq (T.along ρ.toSemiMap.toHom).p T.p).trans (cast_heq _ _).symm)
      ((cast_heq _ _ : HEq (T.along ρ.toSemiMap.toHom).q T.q).trans (cast_heq _ _).symm) hne
    have e1 := FA.DiagonalUnit.action_cast (P := P) h1 T.p
    have e2 := FA.DiagonalUnit.action_cast (P := P) h2 T.q
    have h4 := e1 ▸ e2 ▸ h3
    exact absurd h (not_lt.mpr h4)
  have hzero : IsInitialObj (ρ.replacement.Q.obj T) := by
    by_contra h0
    exact hQ (FModule.Supp.nonzero T h0)
  obtain ⟨hI⟩ := hzero
  have hid : 𝟙 (ρ.replacement.Q.obj T) = 0 := hI.hom_ext _ _
  have h0 := congrArg (fun f => (f.f (FreeResolution.cochainDegree T)).hom (ρ.lamSystem.chain T)) hid
  simpa using h0

variable (p : (Generators.pullback ρ.toSemiMap.toHom P).gen
    ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))
  (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
    ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)))
  (hpq : HEq p q)

include hf hpq in
private theorem mf_action_diag :
    (Generators.pullback ρ.toSemiMap.toHom P).action _ p =
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q := by
  have hvtx := app_vertex ρ.toSemiMap.toHom v hf
  have hp' := FA.DiagonalUnit.action_cast (P := P)
    (hvtx ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1))) p
  have hq' := FA.DiagonalUnit.action_cast (P := P)
    (hvtx ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1))) q
  refine hp'.symm.trans (Eq.trans ?_ hq')
  exact congrArg (P.action v) (eq_of_heq ((cast_heq _ _).trans (hpq.trans (cast_heq _ _).symm)))

include hf hpq in
private theorem mf_vdim_diag : (diagT ρ.toSemiMap.toHom p q).vdim = 0 := by
  have hvtx := app_vertex ρ.toSemiMap.toHom v hf
  have h1 := hvtx ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1))
  have h2 := hvtx ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1))
  have hgr : ∀ {a b : X.toSemiBase.cell 0} (h : a = b) (x : P.gen a),
      P.grade b (cast (congrArg P.gen h) x) = P.grade a x := fun h _ => by subst h; rfl
  have eqg : (Generators.pullback ρ.toSemiMap.toHom P).grade _ p =
      (Generators.pullback ρ.toSemiMap.toHom P).grade _ q := by
    refine (hgr h1 p).symm.trans (Eq.trans ?_ (hgr h2 q))
    exact congrArg (P.grade v) (eq_of_heq ((cast_heq _ _).trans (hpq.trans (cast_heq _ _).symm)))
  unfold FlowTriple.vdim diagT
  dsimp only
  rw [eqg]
  ring

include hf hreg hpq in
private theorem mf_lam_closed_diag :
    ((ρ.replacement.Q.obj (diagT ρ.toSemiMap.toHom p q)).d
      (FreeResolution.cochainDegree (diagT ρ.toSemiMap.toHom p q))
      (FreeResolution.cochainDegree (diagT ρ.toSemiMap.toHom p q) + 1)).hom
        (ρ.lamSystem.chain (diagT ρ.toSemiMap.toHom p q)) = 0 := by
  set t := diagT ρ.toSemiMap.toHom p q with htdef
  have hd := FreeResolution.cochainDegree_homogeneous
    (P := Generators.pullback ρ.toSemiMap.toHom P)
  have hpqa := mf_action_diag ρ v hf p q hpq
  have hfaces : ∀ k ∈ Finset.Ico 1 t.n, ρ.lamSystem.faces t k = 0 := by
    intro k hk
    obtain ⟨_, hn⟩ := Finset.mem_Ico.mp hk
    change k < 1 at hn
    omega
  have hprods : ∀ k, (ρ.lamSystem.products t k).sum (fun _ x => x) = 0 := by
    intro k
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hk, q'⟩ := i
    have hmid := ρ.lamSystem.products_mem t k _ hi
    have h := ρ.lamSystem.products_eq hd t ⟨k, hk⟩ q' hmid.1 hmid.2
    change ρ.lamSystem.products t k ⟨hk, q'⟩ = 0
    rw [h]
    have hk2 : k < 2 := hk
    have hzero : ρ.lamSystem.chain (t.left ⟨k, hk⟩ q' hmid.1) = 0 ∨
        ρ.lamSystem.chain (t.right ⟨k, hk⟩ q' hmid.2) = 0 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with h1 | h1
      · have hk0 : k = 0 := by omega
        refine Or.inr (mf_lam_zero ρ v hf hreg _ ?_)
        have ep := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (t.right_p_total ⟨k, hk⟩ q' hmid.2)
        have eq := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (t.right_q_total ⟨k, hk⟩ q' hmid.2)
        have hlt : (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ q' := by
          rcases hmid.1 with h' | h'
          · exact absurd h' (by omega)
          · exact h'
        have hq' : (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ q' := by
          change (Generators.pullback ρ.toSemiMap.toHom P).action _ q < _
          rw [← hpqa]; exact hlt
        exact eq.trans_lt (hq'.trans_eq ep.symm)
      · refine Or.inl (mf_lam_zero ρ v hf hreg _ ?_)
        have ep := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (t.left_p_total ⟨k, hk⟩ q' hmid.1)
        have eq := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (t.left_q_total ⟨k, hk⟩ q' hmid.1)
        have hlt : (Generators.pullback ρ.toSemiMap.toHom P).action _ q' <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q := by
          rcases hmid.2 with h' | h'
          · change k < 1 at h'; omega
          · exact h'
        have hq' : (Generators.pullback ρ.toSemiMap.toHom P).action _ q' <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p := by
          change _ < (Generators.pullback ρ.toSemiMap.toHom P).action _ p
          rw [hpqa]; exact hlt
        exact eq.trans_lt (hq'.trans_eq ep.symm)
    rcases hzero with hz | hz
    · rw [hz]
      change ((ρ.replacement.Q.prod t ⟨k, hk⟩ q' hmid.1 hmid.2).f _).hom
        (FreeResolution.tensorElem _ _ _ _ _ _ 0 _) = 0
      unfold FreeResolution.tensorElem
      rw [TensorProduct.zero_tmul, map_zero, map_zero]
    · rw [hz]
      change ((ρ.replacement.Q.prod t ⟨k, hk⟩ q' hmid.1 hmid.2).f _).hom
        (FreeResolution.tensorElem _ _ _ _ _ _ _ 0) = 0
      unfold FreeResolution.tensorElem
      rw [TensorProduct.tmul_zero, map_zero, map_zero]
  rw [ρ.lamSystem.boundary t]
  unfold Resolution.systemBoundaryR
  rw [Finset.sum_eq_zero (fun k _ => by rw [hprods k, smul_zero]),
    Finset.sum_eq_zero (fun k hk => by rw [hfaces k hk, smul_zero]), sub_self]

include hf hreg hpq in
/-- **Main local count for the MF resolution**: on a 1-cell lying over a degenerate edge, the
diagonal MF coefficient `EQ.mfCoefficient ρ (diagT ... p q)` is a unit. -/
theorem isUnit_mf_diag : IsUnit (mfCoefficient ρ (diagT ρ.toSemiMap.toHom p q)) := by
  set dt := diagT ρ.toSemiMap.toHom p q with hdt
  have hW : (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X =
      E.toFlowCategoryDiagram.X.pullback ρ.toSemiMap.toHom :=
    ρ.toResolutionAtlasData.pullback_fmodule
  have hstr : Subsingleton (FModule.Strata
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X dt) :=
    subsingleton_strata ρ.toSemiMap.toHom v hf p q hreg _ hW hpq
  have hr : dt.along ρ.toSemiMap.toHom = diagTriple v (p₀ ρ.toSemiMap.toHom v hf p) :=
    along_diag ρ.toSemiMap.toHom v hf p q hpq
  have hEne : Nonempty (E.X.obj (dt.along ρ.toSemiMap.toHom)) := obj_nonempty hreg v _ _ hr
  have hEsub : Subsingleton (E.X.obj (dt.along ρ.toSemiMap.toHom)) := obj_subsingleton hreg v _ _ hr
  have hobj : (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.obj dt =
      E.toFlowCategoryDiagram.X.obj (dt.along ρ.toSemiMap.toHom) := by rw [hW]; rfl
  have hne : Nonempty ((ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.obj dt) := by
    rw [hobj]; exact hEne
  have hsub : Subsingleton ((ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.obj dt) := by
    rw [hobj]; exact hEsub
  have hs : (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X.Supp dt := by
    refine FModule.Supp.nonzero dt (fun hI => ?_)
    obtain ⟨hI⟩ := hI
    obtain ⟨x⟩ := hne
    exact ((hI.to (TopCat.of PEmpty)) x : PEmpty).elim
  set top := FModule.Strata.top
    (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X dt hs with htopdef
  have htop : ∀ s : FModule.Strata
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X dt, s = top :=
    fun s => hstr.elim _ _
  have hcod : ∀ s : FModule.Strata
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.X dt, s.codim = 0 :=
    fun s => by
      rw [htop s]
      exact (FModule.Strata.codim_eq_zero_iff _ dt hs top).mpr rfl
  have hv0 : dt.vdim = 0 := mf_vdim_diag ρ v hf p q hpq
  have hdeg : FreeResolution.cochainDegree dt = 0 := by
    unfold FreeResolution.cochainDegree; omega
  -- 1. The boundary complex vanishes in all degrees because the single stratum has empty boundary.
  have hbdTot : ∀ n, Subsingleton ((HA.totalDiagram (ρ.bdDiag dt)).X n) := by
    intro n
    refine subsingleton_flagSum (ρ.bdDiag dt) (fun a b hab m => ?_) n
    have htop_pair : a.codim = 0 ∧ b.codim = 0 := ⟨hcod a, hcod b⟩
    have iso_bd : (ρ.bdDiag dt).obj a b hab ≅ (ρ.localModel dt a b hab).virtualBd :=
      (ρ.bdTermIso dt a b hab).trans (eqToIso (if_pos htop_pair))
    refine subsingleton_of_cxIso iso_bd m ?_
    refine subsingleton_mfVirtualBd (closedA ρ.geom dt hab) (ρ.localModel dt a b hab) (fun J => ?_) m
    refine Set.eq_empty_of_forall_not_mem fun y hy => ?_
    have hy' : (ρ.subAtlas.atlas dt b).chartLevel J y.val < (⟨a, hab⟩ : {x // x ≤ b}) := hy
    exact absurd (Subtype.ext (hstr.elim _ _)) (ne_of_lt hy')
  have hbd : ∀ n, Subsingleton ((ρ.boundary.obj dt).X n) := fun n =>
    subsingleton_of_cxIso (ρ.bdIso dt) n (hbdTot (n - -dt.vdim))
  set lam := ρ.chainSystem.chain dt with hlam
  have hmu : ρ.mu dt = 0 := (hbd _).elim _ _
  -- 2. The coherent orientation generates `H⁰` of `ρ.relative.obj dt`.
  have hgenO : ∀ x : CornerSpace
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram dt top,
      ∃ φ : ↥(((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).O dt top).fiber x) ≃ₗ[ℤ] ℤ,
        φ ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω dt hs x) = 1 := by
    intro x
    obtain ⟨Φ⟩ := ρ.toResolutionAtlasData.pullback_pinned
    have hE : E.X.Supp (dt.along ρ.toSemiMap.toHom) := by
      refine FModule.Supp.nonzero _ (fun hI => ?_)
      obtain ⟨hI⟩ := hI
      obtain ⟨y⟩ := hEne
      exact ((hI.to (TopCat.of PEmpty)) y : PEmpty).elim
    have hsubE : Subsingleton (E.X.Strata (dt.along ρ.toSemiMap.toHom)) :=
      ⟨fun a b => (Φ.κ dt).symm.injective (hstr.elim _ _)⟩
    have hκ : Φ.κ dt top = FModule.Strata.top E.X (dt.along ρ.toSemiMap.toHom) hE := hsubE.elim _ _
    have key : ∀ (s' : E.X.Strata (dt.along ρ.toSemiMap.toHom)),
        s' = FModule.Strata.top E.X (dt.along ρ.toSemiMap.toHom) hE →
        ∀ (y : CornerSpace E.toFlowCategoryDiagram (dt.along ρ.toSemiMap.toHom) s')
          (θ : ↥(((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).O dt top).fiber x) ≃ₗ[ℤ]
            ↥((ω.O (dt.along ρ.toSemiMap.toHom) s').fiber y)),
          (∀ x' : CornerSpace E.toFlowCategoryDiagram (dt.along ρ.toSemiMap.toHom)
              (FModule.Strata.top E.X (dt.along ρ.toSemiMap.toHom) hE),
            HEq (θ ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω dt hs x))
              (ω.ω (dt.along ρ.toSemiMap.toHom) hE x')) →
          ∃ φ : ↥(((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).O dt top).fiber x) ≃ₗ[ℤ] ℤ,
            φ ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω dt hs x) = 1 := by
      intro s' hs' y θ hθ
      subst hs'
      obtain ⟨φ, hφ⟩ := omega_generates hreg v _ _ hr hE y
      exact ⟨θ.trans φ, by rw [LinearEquiv.trans_apply, eq_of_heq (hθ y), hφ]⟩
    refine key (Φ.κ dt top) hκ (Φ.e dt top x) (Φ.θ dt top x) (fun x' => ?_)
    refine Φ.θ_ω dt hs hE x x' ?_
    have heq : ∀ {α β : Type} (_ : α = β) [Subsingleton β] (a : α) (b : β), HEq a b := by
      intro α β h _ a b
      subst h
      exact heq_of_eq (Subsingleton.elim _ _)
    exact @heq _ _ (congrArg (fun T : TopCat => ↥T) hobj) hEsub x.val x'.val
  have gen : ∀ z₀ : (ρ.relative.obj dt).X (FreeResolution.cochainDegree dt),
      ((ρ.relative.obj dt).d (FreeResolution.cochainDegree dt)
        (FreeResolution.cochainDegree dt + 1)).hom z₀ = 0 →
      ∃ (r : R) (b : (ρ.relative.obj dt).X (FreeResolution.cochainDegree dt - 1)),
        z₀ = r • lam + ((ρ.relative.obj dt).d (FreeResolution.cochainDegree dt - 1)
          (FreeResolution.cochainDegree dt)).hom b := by
    intro z₀ hz₀
    obtain ⟨zl, hzl1, hzl2⟩ := ρ.pair_class dt hs
    rw [hmu, neg_zero, map_zero, zero_add] at hzl1
    refine cone_generates (ρ.bdArrow.app dt) hbd _ lam (ρ.coneIso dt hs) zl hzl1
      (fun m => ?_) z₀ hz₀
    have hsign : ((dt.vdim.negOnePow : ℤˣ) : ℤ) = 1 := by
      rw [hv0, Int.negOnePow_zero, Units.val_one]
    rw [hzl2, hsign, one_smul]
    haveI : Subsingleton (CornerSpace
        (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram dt top) :=
      ⟨fun a b => Subtype.ext (hsub.elim _ _)⟩
    haveI : Nonempty (CornerSpace
        (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram dt top) := by
      obtain ⟨x⟩ := hne
      exact ⟨⟨x, le_of_eq (htop _)⟩⟩
    exact coeffSections_generated ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).O dt top) R
      ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω dt hs)
      ((ResolutionPullback.orientation ω ρ.toSemiMap.toHom).ω_section dt hs) hgenO m
  -- 3. Regularity of the top closed stratum atlas gives a section at `∅`, which via `ρ.normalized`
  -- lifts `ρ.fundamentalCycle dt` to a closed degree-`0` chain `z0` in `ρ.relative.obj dt`.
  have hpull : ∀ J (y : ((ResolutionPullback.atlas A ρ.toSemiMap.toHom).atlas dt top).atlas.charts.space J),
      y ∈ ((ResolutionPullback.atlas A ρ.toSemiMap.toHom).atlas dt top).atlas.charts.reg J := by
    intro J y
    obtain ⟨Φ⟩ := ρ.toResolutionAtlasData.pullback_pinned
    exact ((Φ.h_restriction dt top).2.2.2.2.2.1 J y).mpr
      (all_reg hreg v _ (dt.along ρ.toSemiMap.toHom) hr (Φ.κ dt top) _ _)
  have hsubreg : ∀ J (y : (ρ.subAtlas.atlas dt top).atlas.charts.space J),
      y ∈ (ρ.subAtlas.atlas dt top).atlas.charts.reg J := fun J y =>
    ((ρ.subRestr dt top).2.2.2.2.2.1 J y).mpr (hpull _ _)
  let B := closedA ρ.geom dt (le_refl top)
  have hcorner : CornerSpace
      (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram dt top :=
    ⟨Classical.choice hne, le_of_eq (htop _)⟩
  have hbase : ↥(VA.closedStratum (ρ.subAtlas.atlas dt top).baseStrata
      (⟨top, le_refl top⟩ : {x // x ≤ top})) :=
    ⟨hcorner, le_of_eq (Subtype.ext (hstr.elim _ _))⟩
  let x₀ : B.charts.space ∅ := B.base hbase
  have hx₀ : x₀ ∈ B.charts.reg ∅ := hsubreg ∅ x₀.val
  obtain ⟨Ffr, ⟨V, ι_obs, hι_obs, hcmp_obs, hfund_eq⟩,
    ⟨Jrel, _Jbd, hJrel, _hJbd, _hcone⟩⟩ := ρ.normalized dt hs
  obtain ⟨ι_rel, hι_rel, hcmp_rel, _⟩ := hJrel ∅ ∅ le_rfl
  obtain ⟨z, hdz, hpz⟩ := exists_mf_virtual_lift B
    (ρ.localModel dt top top le_rfl) (ρ.obsModel dt top) (ρ.localPush dt top top le_rfl)
    x₀ hx₀ Ffr V ι_obs hι_obs hcmp_obs ι_rel hι_rel hcmp_rel
  have hdim : (ρ.subAtlas.atlas dt top).baseStrata.dim ⟨top, le_refl top⟩ =
      dt.vdim - (top.codim : ℤ) := by
    rw [ρ.subAtlas.baseStrata_eq]
    exact (ResolutionPullback.diagram E ρ.toSemiMap.toHom).toFlowCategoryDiagram.stratification_dim dt top
  obtain ⟨z0, hz0, hsz⟩ := exists_rel_lift_of_localPush top hdim
    (ρ.relDiag dt) (ρ.obsDiag dt)
    (ρ.relTermIso dt top top le_rfl) (ρ.obsTermIso dt top top le_rfl)
    (ρ.relIso dt) (ρ.obsIso dt)
    (ρ.pushNat dt) (ρ.localPush dt top top le_rfl).push
    (ρ.pushNat_eq dt top top le_rfl) (ρ.sStar.app dt) (ρ.sStar_eq dt)
    z hdz (ρ.fundamentalCycle dt)
    (hfund_eq.trans (congrArg (fun u =>
      ((ρ.obsIso dt).inv.f 0).hom
        (((HA.vertexIncl (ρ.obsDiag dt) top).f 0).hom
          (((ρ.obsTermIso dt top top le_rfl).inv.f 0).hom u))) hpz.symm))
  -- 4. Conclude by `FA.DiagonalUnit.unit_of_fundamental`.
  have hqis : ∀ i, Function.Bijective
      (HomologicalComplex.homologyMap (ρ.replacement.π.app dt) i).hom := by
    intro i
    have : IsIso (HomologicalComplex.homologyMap (ρ.replacement.π.app dt) i) :=
      ρ.replacement.qis dt i
    exact ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap (ρ.replacement.π.app dt) i)
  unfold mfCoefficient
  rw [dif_pos hv0]
  exact unit_of_fundamental (ρ.sStar.app dt) (ρ.replacement.π.app dt)
    (ρ.fundamentalMap.app dt) (FreeResolution.cochainDegree dt) hdeg lam (ρ.lamTilde dt) z0
    (ρ.fundamentalCycle dt) hz0 gen hsz (ρ.fundamental_closed dt) (ρ.pi_lamTilde dt)
    (mf_lam_closed_diag ρ v hf hreg p q hpq) hqis (fun i => ρ.replacement.surj dt i)
    (ρ.constIso dt) (fun k hk => ρ.const_vanish dt k hk)
    (fun w hw hπ => ρ.fundamental_to_one dt hs w hw hπ)

end DiagCell

end DiagonalUnitMF

/-! ### Section 4: Twisted relations (7.6.1) for `EQ.mfCoefficient` and diagonal `= 1` -/

section MFTwistedRelations

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

section CoefRel

variable {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)

/-- `[[E]]` on degree-`0` chains of `ρ.replacement.Q`, read in `R`. -/
private def mfEvalL (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m : ℤ) :
    (ρ.replacement.Q.obj t).X m →ₗ[R] R :=
  if h : m = 0 then
    (ρ.constIso t).symm.toLinearMap ∘ₗ ((ρ.fundamentalMap.app t).f 0).hom ∘ₗ
      ((ρ.replacement.Q.obj t).XIsoOfEq h).hom.hom
  else 0

private theorem mfEvalL_zero_deg (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (x : (ρ.replacement.Q.obj t).X 0) :
    mfEvalL ρ t 0 x = (ρ.constIso t).symm (((ρ.fundamentalMap.app t).f 0).hom x) := by
  unfold mfEvalL
  rw [dif_pos rfl]
  simp

private theorem mfEvalL_of_ne (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m : ℤ)
    (h : m ≠ 0) (x : (ρ.replacement.Q.obj t).X m) : mfEvalL ρ t m x = 0 := by
  unfold mfEvalL
  rw [dif_neg h]
  rfl

private theorem mfEvalL_XIsoOfEq (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    {m m' : ℤ} (h : m = m') (x : (ρ.replacement.Q.obj t).X m) :
    mfEvalL ρ t m' (((ρ.replacement.Q.obj t).XIsoOfEq h).hom.hom x) = mfEvalL ρ t m x := by
  subst h
  simp

private theorem mfCoef_eq (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    mfCoefficient ρ t = mfEvalL ρ t (FreeResolution.cochainDegree t) (ρ.lamTilde t) := by
  unfold mfCoefficient mfEvalL
  by_cases h : t.vdim = 0
  · have h' : FreeResolution.cochainDegree t = 0 := by unfold FreeResolution.cochainDegree; omega
    rw [dif_pos h, dif_pos h']
    rfl
  · have h' : ¬ FreeResolution.cochainDegree t = 0 := by unfold FreeResolution.cochainDegree; omega
    rw [dif_neg h, dif_neg h']
    rfl

private theorem mfEvalL_d (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m m' : ℤ)
    (h : m + 1 = m') (x : (ρ.replacement.Q.obj t).X m) :
    mfEvalL ρ t m' (((ρ.replacement.Q.obj t).d m m').hom x) = 0 := by
  by_cases h0 : m' = 0
  · subst h0
    rw [mfEvalL_zero_deg]
    have hx : ((ρ.fundamentalMap.app t).f m).hom x = 0 := by
      have : Subsingleton ((ρ.const.obj t).X m) := ρ.const_vanish t m (by omega)
      exact Subsingleton.elim _ _
    have hc := congrArg (fun φ => φ.hom x) ((ρ.fundamentalMap.app t).comm m 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [← hc, hx, map_zero, map_zero]
  · rw [mfEvalL_of_ne ρ t m' h0]

private theorem mfEvalL_prod (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (k : Fin (t.n + 1))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q)
    (i j m : ℤ) (h : i + j = m) (hm : m = 0)
    (x : (ρ.replacement.Q.obj (t.left k q hl)).X i)
    (y : (ρ.replacement.Q.obj (t.right k q hr)).X j) :
    mfEvalL ρ t m (((ρ.replacement.Q.prod t k q hl hr).f m).hom
        (FreeResolution.tensorElem _ _ i j m h x y)) =
      mfEvalL ρ (t.left k q hl) i x * mfEvalL ρ (t.right k q hr) j y := by
  subst hm
  rw [mfEvalL_zero_deg]
  have hc := congrArg (fun φ => (φ.f 0).hom (FreeResolution.tensorElem _ _ i j 0 h x y))
    (ρ.fundamentalMap.comm_prod t k q hl hr)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [tensorElem_map] at hc
  rw [← hc]
  by_cases hi : i = 0
  · have hj : j = 0 := by omega
    subst hi hj
    rw [mfEvalL_zero_deg, mfEvalL_zero_deg]
    obtain ⟨a, ha⟩ := (ρ.constIso (t.left k q hl)).surjective
      (((ρ.fundamentalMap.app (t.left k q hl)).f 0).hom x)
    obtain ⟨b, hb⟩ := (ρ.constIso (t.right k q hr)).surjective
      (((ρ.fundamentalMap.app (t.right k q hr)).f 0).hom y)
    rw [← ha, ← hb, ρ.const_prod, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  · have hx : ((ρ.fundamentalMap.app (t.left k q hl)).f i).hom x = 0 := by
      have : Subsingleton ((ρ.const.obj (t.left k q hl)).X i) :=
        ρ.const_vanish (t.left k q hl) i hi
      exact Subsingleton.elim _ _
    rw [hx, tensorElem_zero_left, map_zero, map_zero, mfEvalL_of_ne ρ _ i hi, zero_mul]

private theorem mfEvalL_face (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (m : ℤ)
    (x : (ρ.replacement.Q.obj (t.omit k h0 hn)).X m) :
    mfEvalL ρ t m (((ρ.replacement.Q.face t k h0 hn).f m).hom x) =
      mfEvalL ρ (t.omit k h0 hn) m x := by
  by_cases hm : m = 0
  · subst hm
    rw [mfEvalL_zero_deg, mfEvalL_zero_deg]
    have hc := congrArg (fun φ => (φ.f 0).hom x) (ρ.fundamentalMap.comm_face t k h0 hn)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [← hc]
    obtain ⟨a, ha⟩ := (ρ.constIso (t.omit k h0 hn)).surjective
      (((ρ.fundamentalMap.app (t.omit k h0 hn)).f 0).hom x)
    rw [← ha, ρ.const_face, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · rw [mfEvalL_of_ne ρ _ m hm, mfEvalL_of_ne ρ _ m hm]

private theorem mf_vdim_of_ne (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (h : mfCoefficient ρ t ≠ 0) : t.vdim = 0 := by
  unfold mfCoefficient at h
  by_contra hc
  exact h (dif_neg hc)

/-- (7.6.1) for `EQ.mfCoefficient` on one flow triple `(σ, p, r)`. -/
theorem mf_coef_relation (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    (∑ k : Fin (t.n + 1), (-1 : R) ^ (k : ℕ) *
      ∑ᶠ q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k),
        if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient ρ (t.left k q h.1) * mfCoefficient ρ (t.right k q h.2)
        else 0) =
      ∑ k ∈ Finset.Ico 1 t.n, (-1 : R) ^ k *
        (if h : 0 < k ∧ k < t.n then
          mfCoefficient ρ (t.omit ⟨k, by omega⟩ h.1 h.2) else 0) := by
  have hd := FreeResolution.cochainDegree_homogeneous (P := Generators.pullback ρ.toSemiMap.toHom P)
  by_cases hv : t.vdim = 1
  swap
  · have h1 : ∀ (k : Fin (t.n + 1)) (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k)),
        (if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient ρ (t.left k q h.1) * mfCoefficient ρ (t.right k q h.2)
        else 0) = 0 := by
      intro k q
      split_ifs with h
      · by_contra hne
        have hl := mf_vdim_of_ne ρ _ (left_ne_zero_of_mul hne)
        have hr := mf_vdim_of_ne ρ _ (right_ne_zero_of_mul hne)
        have := hd.prod t k q h.1 h.2
        unfold FreeResolution.cochainDegree at this
        omega
      · rfl
    have h2 : ∀ k : ℕ, (if h : 0 < k ∧ k < t.n then
        mfCoefficient ρ (t.omit ⟨k, by omega⟩ h.1 h.2) else 0) = 0 := by
      intro k
      split_ifs with h
      · by_contra hne
        have ho := mf_vdim_of_ne ρ _ hne
        have := hd.face t ⟨k, by omega⟩ h.1 h.2
        unfold FreeResolution.cochainDegree at this
        omega
      · rfl
    simp only [h1, h2, finsum_zero, mul_zero, Finset.sum_const_zero]
  have hm : FreeResolution.cochainDegree t + 1 = 0 := by unfold FreeResolution.cochainDegree; omega
  have hS : ∀ k : Fin (t.n + 1),
      mfEvalL ρ t (FreeResolution.cochainDegree t + 1)
        ((ρ.lamSystem.products t k.val).sum fun _ x => x) =
      ∑ᶠ q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k),
        if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient ρ (t.left k q h.1) * mfCoefficient ρ (t.right k q h.2)
        else 0 := by
    intro k
    have hterm : ∀ q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k),
        (if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient ρ (t.left k q h.1) * mfCoefficient ρ (t.right k q h.2)
        else 0) =
        mfEvalL ρ t (FreeResolution.cochainDegree t + 1) (ρ.lamSystem.products t k.val ⟨k.isLt, q⟩) := by
      intro q
      split_ifs with h
      · rw [ρ.lamSystem.products_eq hd t k q h.1 h.2,
          mfEvalL_prod ρ t k q h.1 h.2 _ _ _ (hd.prod t k q h.1 h.2) hm, mfCoef_eq, mfCoef_eq]
        rfl
      · have : ρ.lamSystem.products t k.val ⟨k.isLt, q⟩ = 0 := by
          by_contra hne
          exact h (ρ.lamSystem.products_mem t k.val _ (Finsupp.mem_support_iff.mpr hne))
        rw [this, map_zero]
    let e : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k) ≃ Resolution.MiddleIndexR t k.val :=
      { toFun := fun q => ⟨k.isLt, q⟩
        invFun := fun i => i.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [finsum_congr hterm, Finsupp.sum, map_sum]
    refine Eq.symm (Eq.trans (finsum_comp_equiv e
      (f := fun i => mfEvalL ρ t (FreeResolution.cochainDegree t + 1)
        (ρ.lamSystem.products t k.val i))) ?_)
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    exact Finsupp.mem_support_iff.mpr fun h => hi (by
      show mfEvalL ρ t (FreeResolution.cochainDegree t + 1) (ρ.lamSystem.products t k.val i) = 0
      rw [h, map_zero])
  have hF : ∀ k ∈ Finset.Ico 1 t.n,
      mfEvalL ρ t (FreeResolution.cochainDegree t + 1) (ρ.lamSystem.faces t k) =
        (if h : 0 < k ∧ k < t.n then
          mfCoefficient ρ (t.omit ⟨k, by omega⟩ h.1 h.2) else 0) := by
    intro k hk
    obtain ⟨h0, hn⟩ := Finset.mem_Ico.mp hk
    have h' : 0 < k ∧ k < t.n := ⟨h0, hn⟩
    rw [dif_pos h', ρ.lamSystem.faces_eq hd t ⟨k, by omega⟩ h0 hn, mfEvalL_face,
      mfEvalL_XIsoOfEq ρ _ (hd.face t ⟨k, by omega⟩ h0 hn), mfCoef_eq]
    rfl
  have hb := congrArg (mfEvalL ρ t (FreeResolution.cochainDegree t + 1)) (ρ.lamSystem.boundary t)
  rw [mfEvalL_d ρ t _ _ rfl] at hb
  unfold Resolution.systemBoundaryR at hb
  rw [map_sub, map_sum, map_sum] at hb
  simp only [map_zsmul, zsmul_eq_mul] at hb
  rw [Finset.sum_range (fun k => (flowSign k ((Generators.pullback ρ.toSemiMap.toHom P).grade _
      t.p) : R) * mfEvalL ρ t (FreeResolution.cochainDegree t + 1)
        ((ρ.lamSystem.products t k).sum fun _ x => x))] at hb
  have key : ∀ (k : ℕ) (g : ℤ) (x : R),
      (flowSign 0 g : R) * ((flowSign k g : R) * x) = (-1) ^ k * x := by
    intro k g x
    rw [← mul_assoc, ← Int.cast_mul, flowSign_mul]
    push_cast
    rfl
  have := congrArg ((flowSign 0 ((Generators.pullback ρ.toSemiMap.toHom P).grade _ t.p) : R)
    * ·) hb
  simp only [mul_zero, mul_sub, Finset.mul_sum, key] at this
  refine Eq.trans ?_ (Eq.trans (sub_eq_zero.mp this.symm) ?_)
  · exact Finset.sum_congr rfl fun k _ => by rw [hS k]
  · exact Finset.sum_congr rfl fun k hk => by rw [hF k hk]

end CoefRel

section DiagOne

private theorem mf_app_const {n : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex n) X.toSemiBase)
    (v : X.cell 0) (hf : f.app (topStdSimplex n) = degenerateSimplex X v n) {m : ℕ}
    (σ : (SemiBase.stdSimplex n).cell m) : f.app σ = degenerateSimplex X v m := by
  have e : σ = (SemiBase.stdSimplex n).face (topStdSimplex n) σ.1 σ.2 := Subtype.ext rfl
  refine (congrArg (fun s => f.app s) e).trans ((f.comm _ _ _).trans ?_)
  rw [hf]
  show X.map (X.map v (fun _ => 0) monotone_const) σ.1 σ.2.monotone =
    X.map v (fun _ => 0) monotone_const
  rw [X.map_comp]
  rfl

private theorem mf_face_const (v : X.cell 0) {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (hf : StrictMono f) :
    X.toSemiBase.face (degenerateSimplex X v n) f hf = degenerateSimplex X v m := by
  show X.map (X.map v (fun _ => 0) monotone_const) f hf.monotone =
    X.map v (fun _ => 0) monotone_const
  rw [X.map_comp]
  rfl

private def MFIsConst {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) (v : X.cell 0) : Prop :=
  ρ.toSemiMap.toHom.app (topStdSimplex n) = degenerateSimplex X v n

private theorem mf_vert {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) {v : X.cell 0}
    (hρ : MFIsConst ρ v) (y : (SemiBase.stdSimplex n).cell 0) : ρ.toSemiMap.toHom.app y = v :=
  (mf_app_const ρ.toSemiMap.toHom v hρ y).trans (deg_zero v)

private def MFMx {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) {v : X.cell 0}
    (hρ : MFIsConst ρ v) {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m) (a b : P.gen v) : R :=
  mfCoefficientAt ρ σ (cast (congrArg P.gen (mf_vert ρ hρ _).symm) a)
    (cast (congrArg P.gen (mf_vert ρ hρ _).symm) b)

private theorem mfCoefAt_congr {n m : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)
    (σ : (SemiBase.stdSimplex n).cell m)
    {p p' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ)}
    {q q' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ)}
    (hp : p = p') (hq : q = q') : mfCoefficientAt ρ σ p q = mfCoefficientAt ρ σ p' q' := by
  rw [hp, hq]

private theorem mfCoefAt_congr_sigma {n m m' : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)
    {σ : (SemiBase.stdSimplex n).cell m} {σ' : (SemiBase.stdSimplex n).cell m'}
    (h : (⟨m, σ⟩ : Σ k, (SemiBase.stdSimplex n).cell k) = ⟨m', σ'⟩)
    {p : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ)}
    {q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ)}
    {p' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ')}
    {q' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ')}
    (hp : HEq p p') (hq : HEq q q') : mfCoefficientAt ρ σ p q = mfCoefficientAt ρ σ' p' q' := by
  obtain ⟨rfl, hσ⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  rfl

private theorem MFMx_face (F : MFResolutionFaceData (E := E) (A := A) (ω := ω) (R := R))
    {n m : ℕ} (τ : MFAugmentedResolutionCell E A ω R n) {v : X.cell 0} (hτ : MFIsConst τ v)
    (σ : (SemiBase.stdSimplex n).cell m) (ρ' : MFAugmentedResolutionCell E A ω R m)
    (hρ' : F.face τ σ.1 σ.2 = ρ') (hc : MFIsConst ρ' v) (a b : P.gen v) :
    MFMx τ hτ σ a b = MFMx ρ' hc (topStdSimplex m) a b := by
  subst hρ'
  unfold MFMx
  rw [F.coefficient_face]
  exact mfCoefAt_congr τ σ
    (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm))
    (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm))

private theorem MFMx_ne {n m : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) {v : X.cell 0}
    (hρ : MFIsConst ρ v) (σ : (SemiBase.stdSimplex n).cell m) (a b : P.gen v)
    (h : MFMx ρ hρ σ a b ≠ 0) :
    Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) m a b) := by
  unfold MFMx mfCoefficientAt at h
  split_ifs at h with hadm
  · have hadm' : 0 < m ∨
        P.action (X.toSemiBase.vertex (degenerateSimplex X v m))
          (cast (congrArg P.gen (degenerateSimplex_vertex X v m).symm) a) <
        P.action (X.toSemiBase.lastVertex (degenerateSimplex X v m))
          (cast (congrArg P.gen (degenerateSimplex_lastVertex X v m).symm) b) := by
      refine hadm.imp id (fun hlt => ?_)
      have e1 := FA.DiagonalUnit.action_cast (P := P)
        (mf_vert ρ hρ ((SemiBase.stdSimplex n).vertex σ)).symm a
      have e2 := FA.DiagonalUnit.action_cast (P := P)
        (mf_vert ρ hρ ((SemiBase.stdSimplex n).lastVertex σ)).symm b
      have e3 := FA.DiagonalUnit.action_cast (P := P) (degenerateSimplex_vertex X v m).symm a
      have e4 := FA.DiagonalUnit.action_cast (P := P) (degenerateSimplex_lastVertex X v m).symm b
      rw [e3, e4]
      exact lt_of_eq_of_lt e1.symm (lt_of_lt_of_eq hlt e2)
    unfold degenerateFlowSpace FModule.space
    rw [dif_pos hadm']
    by_contra hne
    refine h (mfCoefficient_eq_zero_of_isEmpty ρ _ ⟨fun x => hne ⟨?_⟩⟩)
    refine cast ?_ x
    refine congrArg (fun T : TopCat => ↥T) ?_
    rw [ρ.toResolutionAtlasData.pullback_fmodule]
    refine congrArg E.toFlowCategoryDiagram.X.obj ?_
    refine flowTriple_ext (P := P) rfl (heq_of_eq (mf_app_const ρ.toSemiMap.toHom v hρ σ)) ?_ ?_
    · exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
    · exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
  · exact absurd rfl h

private def mfBdPart (ρ : MFAugmentedResolutionCell E A ω R 1)
    (w : MFAugmentedResolutionCell E A ω R 0) :
    ∀ m : ℕ, m + 1 ≤ 2 → MFAugmentedResolutionCell E A ω R m
  | 0, _ => w
  | 1, _ => ρ
  | _ + 2, h => absurd h (by omega)

private theorem mf_strictMono_three (f : Fin 3 → Fin 3) (hf : StrictMono f) : f = id := by
  revert hf
  revert f
  unfold StrictMono
  decide

/-- **Proposition 7.7.4 / §8.7.4**: on a loop `ρ` of `mfResolutionSemiBase F` over a degenerate
edge at `v`, every diagonal MF coefficient equals `1`. -/
theorem mf_degenerateDiagonalUnit
    (F : MFResolutionFaceData (E := E) (A := A) (ω := ω) (R := R))
    (π : SemiMap (mfResolutionSemiBase F) X.toSemiBase)
    (hπ : ∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    (hb : boundaryLifting π) (hreg : DegenerateDiagonalRegular E A ω)
    (v : X.cell 0) (ρ : (mfResolutionSemiBase F).cell 1)
    (hv : (mfResolutionSemiBase F).vertex (n := 1) ρ =
      (mfResolutionSemiBase F).lastVertex (n := 1) ρ)
    (hf : ρ.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex X v 1)
    (p : (Generators.pullback ρ.toSemiMap.toHom P).gen
      ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
      ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)))
    (hpq : HEq p q) :
    mfCoefficientAt ρ (topStdSimplex 1) p q = 1 := by
  have hρ : MFIsConst ρ v := hf
  obtain ⟨w, hw⟩ : ∃ w : MFAugmentedResolutionCell E A ω R 0,
      w = (mfResolutionSemiBase F).vertex (n := 1) ρ := ⟨_, rfl⟩
  have hface : ∀ (g : Fin 1 → Fin 2) (hg : StrictMono g), F.face ρ g hg = w := by
    intro g hg
    have two : ∀ x : Fin 2, x = 0 ∨ x = Fin.last 1 := by decide
    rcases two (g 0) with h | h
    · have e : g = fun _ => 0 := funext fun i => by rw [Fin.eq_zero i]; exact h
      subst e
      exact hw.symm
    · have e : g = fun _ => Fin.last 1 := funext fun i => by rw [Fin.eq_zero i]; exact h
      subst e
      exact hv.symm.trans hw.symm
  have hwc : MFIsConst w v := by
    unfold MFIsConst
    rw [← hface (fun _ => 0) (strictMono_fin_one _)]
    exact (F.base_face ρ (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0)).trans
      (mf_app_const ρ.toSemiMap.toHom v hρ _)
  let lift : LiftBoundary π (degenerateSimplex X v 2) :=
    { part := fun m h _ _ => mfBdPart ρ w m h
      part_app := fun m h f hf => by
        rw [hπ, mf_face_const]
        match m, h with
        | 0, _ => exact hwc
        | 1, _ => exact hρ
        | _ + 2, h => omega
      part_face := fun {m k} h hk hmk f hf g hg => by
        have hk1 : k = 1 := by omega
        have hm0 : m = 0 := by omega
        subst hk1 hm0
        exact hface g hg }
  obtain ⟨τ, hτ1, hτ2⟩ := hb 2 (degenerateSimplex X v 2) lift
  have hτ : MFIsConst τ v := (hπ τ).symm.trans hτ1
  have hedgeF : ∀ (f : Fin 2 → Fin 3) (hf : StrictMono f), F.face τ f hf = ρ :=
    fun f hf => hτ2 1 (by omega) f hf
  have hvtxF : ∀ (f : Fin 1 → Fin 3) (hf : StrictMono f), F.face τ f hf = w :=
    fun f hf => hτ2 0 (by omega) f hf
  set c : P.gen v → P.gen v → R := MFMx ρ hρ (topStdSimplex 1) with hcd
  set d : P.gen v → P.gen v → R := MFMx w hwc (topStdSimplex 0) with hdd
  set hm2 : P.gen v → P.gen v → R := MFMx τ hτ (topStdSimplex 2) with hhd
  have hedge : ∀ (σ : (SemiBase.stdSimplex 2).cell 1) (a b : P.gen v),
      MFMx τ hτ σ a b = c a b := fun σ a b => by
    rw [hcd]; exact MFMx_face F τ hτ σ ρ (hedgeF σ.1 σ.2) hρ a b
  have hvtx : ∀ (σ : (SemiBase.stdSimplex 2).cell 0) (a b : P.gen v),
      MFMx τ hτ σ a b = d a b := fun σ a b => by
    rw [hdd]; exact MFMx_face F τ hτ σ w (hvtxF σ.1 σ.2) hwc a b
  have htop : ∀ (σ : (SemiBase.stdSimplex 2).cell 2) (a b : P.gen v),
      MFMx τ hτ σ a b = hm2 a b := fun σ a b => by
    have e : σ = topStdSimplex 2 := Subtype.ext (mf_strictMono_three σ.1 σ.2)
    rw [hhd, e]
  -- Evaluate (7.6.1) on the top triple of `τ` for `(a, b)`.
  let vtx2 : Fin 3 → (SemiBase.stdSimplex 2).cell 0 := fun i => ⟨fun _ => i, strictMono_fin_one _⟩
  let eG : ∀ i : Fin 3, P.gen v → (Generators.pullback τ.toSemiMap.toHom P).gen (vtx2 i) :=
    fun i a => cast (congrArg P.gen (mf_vert τ hτ (vtx2 i)).symm) a
  have eG_heq : ∀ (i : Fin 3) (a : P.gen v), HEq (eG i a) a := fun i a => cast_heq _ _
  have hrel : ∀ a b : P.gen v,
      (∑ᶠ q', d a q' * hm2 q' b) - (∑ᶠ q', c a q' * c q' b) + (∑ᶠ q', hm2 a q' * d q' b) =
        - c a b := by
    intro a b
    let t : FlowTriple (Generators.pullback τ.toSemiMap.toHom P) :=
      ⟨2, topStdSimplex 2, eG 0 a, eG (Fin.last 2) b, Or.inl Nat.two_pos⟩
    have hr := mf_coef_relation τ t
    rw [show Finset.Ico 1 t.n = {1} from rfl, Finset.sum_singleton,
      dif_pos (show 0 < 1 ∧ 1 < t.n from ⟨Nat.zero_lt_one, Nat.one_lt_two⟩)] at hr
    let k1 : Fin (t.n + 1) := ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩
    have hk1_0 : 0 < k1.val := Nat.zero_lt_one
    have hk1_n : k1.val < t.n := Nat.one_lt_two
    have hRHS : mfCoefficient τ (t.omit k1 hk1_0 hk1_n) = c a b := by
      have h1 : mfCoefficient τ (t.omit k1 hk1_0 hk1_n) =
          mfCoefficientAt τ (t.omit k1 hk1_0 hk1_n).σ
            (t.omit k1 hk1_0 hk1_n).p (t.omit k1 hk1_0 hk1_n).q := by
        unfold mfCoefficientAt
        rw [dif_pos (t.omit k1 hk1_0 hk1_n).allowed]
      rw [h1]
      have hσ : (⟨(t.omit k1 hk1_0 hk1_n).n, (t.omit k1 hk1_0 hk1_n).σ⟩ :
          Σ m, (SemiBase.stdSimplex 2).cell m) =
          ⟨1, ⟨Fin.succAbove (1 : Fin 3), Fin.strictMono_succAbove _⟩⟩ := rfl
      refine (mfCoefAt_congr_sigma τ hσ ?_ ?_).trans
        (hedge ⟨Fin.succAbove (1 : Fin 3), Fin.strictMono_succAbove _⟩ a b)
      · exact (Sigma.mk.inj_iff.1 (t.omit_p_total k1 hk1_0 hk1_n)).2.trans
          ((eG_heq 0 a).trans (cast_heq _ _).symm)
      · exact (Sigma.mk.inj_iff.1 (t.omit_q_total k1 hk1_0 hk1_n)).2.trans
          ((eG_heq (Fin.last 2) b).trans (cast_heq _ _).symm)
    have hterm_k : ∀ (k : Fin 3) (x : P.gen v),
        (if h : (0 < k.val ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback τ.toSemiMap.toHom P).action _ (eG k x)) ∧
            (k.val < t.n ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ (eG k x) <
              (Generators.pullback τ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient τ (t.left k (eG k x) h.1) * mfCoefficient τ (t.right k (eG k x) h.2)
        else 0) =
        MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x *
        MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b := by
      intro k x
      have hL_eq : ∀ hl, mfCoefficient τ (t.left k (eG k x) hl) =
          MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x := fun hl => by
        have h1 : mfCoefficient τ (t.left k (eG k x) hl) =
            mfCoefficientAt τ (t.left k (eG k x) hl).σ (t.left k (eG k x) hl).p
              (t.left k (eG k x) hl).q := by
          unfold mfCoefficientAt
          rw [dif_pos (t.left k (eG k x) hl).allowed]
        rw [h1]
        have hσ : (⟨(t.left k (eG k x) hl).n, (t.left k (eG k x) hl).σ⟩ :
            Σ m, (SemiBase.stdSimplex 2).cell m) =
            ⟨_, ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩⟩ := by
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => Fin.ext ?_)))
          exact (Nat.zero_add _).symm
        exact mfCoefAt_congr_sigma τ hσ
          ((Sigma.mk.inj_iff.1 (t.left_p_total k (eG k x) hl)).2.trans
            ((eG_heq 0 a).trans (cast_heq _ _).symm))
          ((Sigma.mk.inj_iff.1 (t.left_q_total k (eG k x) hl)).2.trans
            ((eG_heq k x).trans (cast_heq _ _).symm))
      have hR_eq : ∀ hr', mfCoefficient τ (t.right k (eG k x) hr') =
          MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b := fun hr' => by
        have h1 : mfCoefficient τ (t.right k (eG k x) hr') =
            mfCoefficientAt τ (t.right k (eG k x) hr').σ (t.right k (eG k x) hr').p
              (t.right k (eG k x) hr').q := by
          unfold mfCoefficientAt
          rw [dif_pos (t.right k (eG k x) hr').allowed]
        rw [h1]
        have hσ : (⟨(t.right k (eG k x) hr').n, (t.right k (eG k x) hr').σ⟩ :
            Σ m, (SemiBase.stdSimplex 2).cell m) =
            ⟨_, ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩⟩ := rfl
        exact mfCoefAt_congr_sigma τ hσ
          ((Sigma.mk.inj_iff.1 (t.right_p_total k (eG k x) hr')).2.trans
            ((eG_heq k x).trans (cast_heq _ _).symm))
          ((Sigma.mk.inj_iff.1 (t.right_q_total k (eG k x) hr')).2.trans
            ((eG_heq (Fin.last 2) b).trans (cast_heq _ _).symm))
      split_ifs with h
      · rw [hL_eq h.1, hR_eq h.2]
      · symm
        by_contra hne
        apply h
        have hneL : MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x ≠ 0 :=
          left_ne_zero_of_mul hne
        have hneR : MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b ≠ 0 :=
          right_ne_zero_of_mul hne
        unfold MFMx mfCoefficientAt at hneL hneR
        constructor
        · by_contra hno
          rw [not_or] at hno
          apply hneL
          rw [dif_neg]
          rintro (hpos | hlt)
          · exact hno.1 (by simpa using hpos)
          · have e1 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ ((SemiBase.stdSimplex 2).vertex
                ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩)).symm a
            have e2 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ ((SemiBase.stdSimplex 2).lastVertex
                ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩)).symm x
            have e3 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ (vtx2 0)).symm a
            have e4 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ (vtx2 k)).symm x
            exact hno.2 (by
              change (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 0) (eG 0 a) <
                (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 k) (eG k x)
              change P.action _ _ < P.action _ _
              rw [e3, e4]
              exact lt_of_eq_of_lt e1.symm (lt_of_lt_of_eq hlt e2))
        · by_contra hno
          rw [not_or] at hno
          apply hneR
          rw [dif_neg]
          rintro (hpos | hlt)
          · exact hno.1 (by
              change k.val < 2
              have : 0 < (Fin.last 2 : Fin 3).val - k.val := hpos
              simp only [Fin.val_last] at this
              omega)
          · have e1 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ ((SemiBase.stdSimplex 2).vertex
                ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩)).symm x
            have e2 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ ((SemiBase.stdSimplex 2).lastVertex
                ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩)).symm b
            have e3 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ (vtx2 k)).symm x
            have e4 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ (vtx2 (Fin.last 2))).symm b
            exact hno.2 (by
              change (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 k) (eG k x) <
                (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 (Fin.last 2)) (eG (Fin.last 2) b)
              change P.action _ _ < P.action _ _
              rw [e3, e4]
              exact lt_of_eq_of_lt e1.symm (lt_of_lt_of_eq hlt e2))
    have hsum_k : ∀ k : Fin 3,
        (∑ᶠ q' : (Generators.pullback τ.toSemiMap.toHom P).gen
            ((SemiBase.stdSimplex 2).vertexAt t.σ k),
          if h : (0 < k.val ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ t.p <
                (Generators.pullback τ.toSemiMap.toHom P).action _ q') ∧
              (k.val < t.n ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ q' <
                (Generators.pullback τ.toSemiMap.toHom P).action _ t.q) then
            mfCoefficient τ (t.left k q' h.1) * mfCoefficient τ (t.right k q' h.2)
          else 0) =
        ∑ᶠ x : P.gen v,
          MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x *
          MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b := by
      intro k
      let eqv : P.gen v ≃ (Generators.pullback τ.toSemiMap.toHom P).gen (vtx2 k) :=
        Equiv.cast (congrArg P.gen (mf_vert τ hτ (vtx2 k)).symm)
      change (∑ᶠ q' : (Generators.pullback τ.toSemiMap.toHom P).gen (vtx2 k),
          if h : (0 < k.val ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ t.p <
                (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 k) q') ∧
              (k.val < t.n ∨ (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 k) q' <
                (Generators.pullback τ.toSemiMap.toHom P).action _ t.q) then
            mfCoefficient τ (t.left k q' h.1) * mfCoefficient τ (t.right k q' h.2)
          else 0) = _
      rw [← finsum_comp_equiv eqv]
      exact finsum_congr fun x => hterm_k k x
    have hsum_all :
        (∑ k : Fin 3, (-1 : R) ^ (k : ℕ) *
          ∑ᶠ q' : (Generators.pullback τ.toSemiMap.toHom P).gen
              ((SemiBase.stdSimplex 2).vertexAt t.σ k),
            if h : (0 < k.val ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ t.p <
                  (Generators.pullback τ.toSemiMap.toHom P).action _ q') ∧
                (k.val < t.n ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ q' <
                  (Generators.pullback τ.toSemiMap.toHom P).action _ t.q) then
              mfCoefficient τ (t.left k q' h.1) * mfCoefficient τ (t.right k q' h.2)
            else 0) =
        ∑ k : Fin 3, (-1 : R) ^ (k : ℕ) *
          ∑ᶠ x : P.gen v,
            MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x *
            MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b :=
      Finset.sum_congr rfl fun k _ => congrArg _ (hsum_k k)
    have hr' := hsum_all.symm.trans (hr.trans (congrArg ((-1 : R) ^ 1 * ·) hRHS))
    rw [Fin.sum_univ_three] at hr'
    have h0L : ∀ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 0, intervalEmb_strictMono _ _⟩ a x = d a x :=
      fun x => hvtx _ a x
    have h0R : ∀ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b =
        hm2 x b := fun x => htop _ x b
    have h1L : ∀ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 1, intervalEmb_strictMono _ _⟩ a x = c a x :=
      fun x => hedge _ a x
    have h1R : ∀ x, MFMx τ hτ ⟨intervalEmb (1 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b =
        c x b := fun x => hedge _ x b
    have h2L : ∀ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 2, intervalEmb_strictMono _ _⟩ a x = hm2 a x :=
      fun x => htop _ a x
    have h2R : ∀ x, MFMx τ hτ ⟨intervalEmb (2 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b =
        d x b := fun x => hvtx _ x b
    have hfin0 : (∑ᶠ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 0, intervalEmb_strictMono _ _⟩ a x *
        MFMx τ hτ ⟨intervalEmb (0 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b) =
        ∑ᶠ x, d a x * hm2 x b := finsum_congr fun x => by rw [h0L x, h0R x]
    have hfin1 : (∑ᶠ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 1, intervalEmb_strictMono _ _⟩ a x *
        MFMx τ hτ ⟨intervalEmb (1 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b) =
        ∑ᶠ x, c a x * c x b := finsum_congr fun x => by rw [h1L x, h1R x]
    have hfin2 : (∑ᶠ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 2, intervalEmb_strictMono _ _⟩ a x *
        MFMx τ hτ ⟨intervalEmb (2 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b) =
        ∑ᶠ x, hm2 a x * d x b := finsum_congr fun x => by rw [h2L x, h2R x]
    rw [hfin0, hfin1, hfin2] at hr'
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hr'
    linear_combination hr'
  set p₀' : P.gen v :=
    cast (congrArg P.gen (mf_vert ρ hρ ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))) p with hp₀'
  have hp₀p : HEq p₀' p := cast_heq _ _
  have hc1 : c p₀' p₀' = mfCoefficientAt ρ (topStdSimplex 1) p q := by
    rw [hcd]
    exact mfCoefAt_congr ρ _ (eq_of_heq ((cast_heq _ _).trans hp₀p))
      (eq_of_heq ((cast_heq _ _).trans (hp₀p.trans hpq)))
  have hc2 : mfCoefficientAt ρ (topStdSimplex 1) p q =
      mfCoefficient ρ (diagT ρ.toSemiMap.toHom p q) := by
    unfold mfCoefficientAt
    rw [dif_pos (Or.inl Nat.one_pos)]
    rfl
  have hunit : IsUnit (c p₀' p₀') := by
    rw [hc1, hc2]
    exact isUnit_mf_diag ρ v hf hreg p q hpq
  rw [← hc1]
  have hV : ∀ x y : P.gen v, Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 0 x y) →
      P.action v x < P.action v y := by
    intro x y hne
    by_cases hadm : 0 < 0 ∨
        P.action (X.toSemiBase.vertex (degenerateSimplex X v 0))
          (cast (congrArg P.gen (degenerateSimplex_vertex X v 0).symm) x) <
        P.action (X.toSemiBase.lastVertex (degenerateSimplex X v 0))
          (cast (congrArg P.gen (degenerateSimplex_lastVertex X v 0).symm) y)
    · rcases hadm with h | h
      · exact absurd h (lt_irrefl 0)
      · have e3 := FA.DiagonalUnit.action_cast (P := P) (degenerateSimplex_vertex X v 0).symm x
        have e4 := FA.DiagonalUnit.action_cast (P := P) (degenerateSimplex_lastVertex X v 0).symm y
        rw [e3, e4] at h
        exact h
    · unfold degenerateFlowSpace FModule.space at hne
      rw [dif_neg hadm] at hne
      obtain ⟨z⟩ := hne
      exact z.elim
  have hstep : ∀ (i : ℕ) (x y : P.gen v), x ≠ y →
      Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) i x y) →
      Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 0 x y) := by
    intro i x y hxy hne
    by_contra h0
    exact not_isEmpty_of_nonempty _ (hreg.1 v x y hxy (not_nonempty_iff.mp h0) i)
  refine diagonal_coefficient_eq_one (P.action v) _ _ _ c hm2 d hV (hstep 1) (hstep 2)
    (fun x y h => ?_) (fun x y h => ?_) (fun x y h => ?_) p₀' (-1) (-1) ?_ hunit
  · rw [hcd] at h
    exact MFMx_ne ρ hρ _ x y h
  · rw [hhd] at h
    exact MFMx_ne τ hτ _ x y h
  · rw [hdd] at h
    exact MFMx_ne w hwc _ x y h
  · linear_combination hrel p₀' p₀'

end DiagOne

end MFTwistedRelations

/-! ### Section 5: Loop triviality and `HF08MFDescentStatement` -/

section MFDescentMain

variable {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {orient : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

private lemma mf_loop_vertex (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) :
    k.toSemiMap.app 0 ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)) = v := by
  have h := k.toSemiMap.comm (topStdSimplex 1) (fun _ : Fin 1 => 0) (strictMono_fin_one _)
  refine h.trans ?_
  rw [hk]
  exact degenerateSimplex_vertex Z v 1

private lemma mf_loop_lastVertex (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) :
    k.toSemiMap.app 0 ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)) = v := by
  have h := k.toSemiMap.comm (topStdSimplex 1) (fun _ : Fin 1 => Fin.last 1) (strictMono_fin_one _)
  refine h.trans ?_
  rw [hk]
  exact degenerateSimplex_lastVertex Z v 1

private def mfLoopCoeff (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) (p q : P.gen v) : R :=
  mfCoefficientAt k (topStdSimplex 1)
    (cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p)
    (cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q)

private lemma mfLoopCoeff_eq (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) (p q : P.gen v) :
    mfLoopCoeff k v hk p q = mfCoefficient k
      ⟨1, topStdSimplex 1, cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p,
        cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q, Or.inl Nat.one_pos⟩ := by
  unfold mfLoopCoeff mfCoefficientAt
  rw [dif_pos (Or.inl Nat.one_pos)]

private lemma mfLoopCoeff_grade (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) (p q : P.gen v)
    (h : mfLoopCoeff k v hk p q ≠ 0) : P.grade v q = P.grade v p := by
  rw [mfLoopCoeff_eq] at h
  set t : FlowTriple (Generators.pullback k.toSemiMap.toHom P) :=
    ⟨1, topStdSimplex 1, cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p,
      cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q, Or.inl Nat.one_pos⟩ with ht
  have hv : t.vdim = 0 := by
    by_contra hne
    apply h
    unfold mfCoefficient
    rw [dif_neg hne]
  have e : t.vdim = P.grade _ (cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q) -
      P.grade _ (cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p) + ((1 : ℕ) : ℤ) - 1 := rfl
  rw [e, grade_cast (mf_loop_lastVertex k v hk).symm, grade_cast (mf_loop_vertex k v hk).symm] at hv
  omega

private lemma mfLoopCoeff_flows (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1)
    (hdeg : ∀ p q : P.gen v, p ≠ q →
      IsEmpty (degenerateFlowSpace E (degenerateSimplex Z v) (degenerateSimplex_vertex Z v)
        (degenerateSimplex_lastVertex Z v) 0 p q) →
      ∀ i : ℕ, IsEmpty (degenerateFlowSpace E (degenerateSimplex Z v)
        (degenerateSimplex_vertex Z v) (degenerateSimplex_lastVertex Z v) i p q))
    (p q : P.gen v) (hpq : p ≠ q) (h : mfLoopCoeff k v hk p q ≠ 0) : Flows E v p q := by
  by_contra hne
  have h1 := hdeg p q hpq (not_nonempty_iff.mp hne) 1
  rw [degenerateFlowSpace_eq v 1 p q (Or.inl Nat.one_pos)] at h1
  apply h
  rw [mfLoopCoeff_eq]
  refine mfCoefficient_eq_zero_of_isEmpty k _ ?_
  set t : FlowTriple (Generators.pullback k.toSemiMap.toHom P) :=
    ⟨1, topStdSimplex 1, cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p,
      cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q, Or.inl Nat.one_pos⟩ with ht
  have e : t.along k.toSemiMap.toHom = vertexTriple v 1 p q (Or.inl Nat.one_pos) := by
    refine FlowTriple.ext_total ?_ ?_ ?_
    · exact congrArg (Sigma.mk (β := fun n => Z.cell n) 1) hk
    · refine total_of_heq (congrArg (fun σ : Z.cell 1 => Z.toSemiBase.vertex σ) hk) ?_
      exact ((cast_heq _ _).trans (cast_heq _ p)).trans (cast_heq _ p).symm
    · refine total_of_heq (congrArg (fun σ : Z.cell 1 => Z.toSemiBase.lastVertex σ) hk) ?_
      exact ((cast_heq _ _).trans (cast_heq _ q)).trans (cast_heq _ q).symm
  rw [k.toResolutionAtlasData.pullback_fmodule]
  show IsEmpty ↥(E.toFlowCategoryDiagram.X.obj (t.along k.toSemiMap.toHom))
  rw [e]
  exact h1

/-- Every loop of `mfResolutionSemiBase F` over a degenerate edge is chain homotopic to the
identity. -/
theorem mf_resolution_loop
    (F : MFResolutionFaceData (E := E) (A := A) (ω := orient) (R := R))
    (π : SemiMap (mfResolutionSemiBase F) Z.toSemiBase)
    (hπ : ∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    {S : Type} [Ring S] {G : GradedRingStr S}
    (Ht : DgNerveDiagram.{0, 1, 0} (mfResolutionSemiBase F) S G)
    (e : ∀ v : (mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ novikovSubmodule R
        (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
    (hres : IsMFResolutionDiagram Ht e)
    (hreg : DegenerateDiagonalRegular E A orient)
    (hlift : boundaryLifting π)
    (k : (mfResolutionSemiBase F).cell 1) (w : (mfResolutionSemiBase F).cell 0)
    (p : (mfResolutionSemiBase F).vertex k = w) (q : (mfResolutionSemiBase F).lastVertex k = w)
    (hk : ∃ v, π.app 1 k = degLoop Z v) :
    ChainHomotopic
      (edgeBetween Ht.toH0Diagram.obj Ht.toH0Diagram.edge k p q)
      (ChainMap.id (Ht.toH0Diagram.obj w)) := by
  obtain ⟨v, hv⟩ := hk
  have hsimp : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1 :=
    (hπ k).symm.trans hv
  set V := (mfResolutionSemiBase F).vertex (n := 1) k with hV
  set L := (mfResolutionSemiBase F).lastVertex (n := 1) k with hL
  have hVz : V.toSemiMap.app 0 (topStdSimplex 0) = v :=
    (F.base_face k (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0)).trans
      (mf_loop_vertex k v hsimp)
  have hLz : L.toSemiMap.app 0 (topStdSimplex 0) = v :=
    (F.base_face k (fun _ => Fin.last 1) (strictMono_fin_one _) (topStdSimplex 0)).trans
      (mf_loop_lastVertex k v hsimp)
  have hbij : Function.Bijective (Ht.map k).toLinearMap := by
    refine bijective_of_coeff (P := P) (R := R) (v := v) hVz hLz (e V) (e L)
      (Ht.map k).toLinearMap
      (fun p' q' => mfCoefficientAt k (topStdSimplex 1)
        (cast (congrArg P.gen
          (F.base_face k (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0))) p')
        (cast (congrArg P.gen
          (F.base_face k (fun _ => Fin.last 1) (strictMono_fin_one _) (topStdSimplex 0))) q'))
      (fun x q' => hres k x q') (Flows E v) ?_ ?_ ?_ (fun _ _ _ => Flows.trans)
      (fun _ _ => Flows.action_lt) (flows_finite v)
    · intro p'
      simp only [cast_cast]
      have hloop : (mfResolutionSemiBase F).vertex (n := 1) k =
          (mfResolutionSemiBase F).lastVertex (n := 1) k := p.trans q.symm
      exact mf_degenerateDiagonalUnit F π hπ hlift hreg v k hloop hsimp _ _
        ((cast_heq _ p').trans (cast_heq _ p').symm)
    · intro p' q' hne h
      simp only [cast_cast] at h
      exact mfLoopCoeff_flows k v hsimp (hreg.1 v) p' q' hne h
    · intro p' q' h
      simp only [cast_cast] at h
      exact mfLoopCoeff_grade k v hsimp p' q' h
  set K := Ht.toH0Diagram with hK
  set f := edgeBetween K.obj K.edge k p q with hf
  have hfbij : Function.Bijective f.toHom.toLinearMap := by
    have he : (f.toHom.toLinearMap : (K.obj w).toGradedModule.carrier →
          (K.obj w).toGradedModule.carrier) =
        (fun y => cast (congrArg (fun u => (K.obj u).toGradedModule.carrier) q) y) ∘
          (Ht.map k).toLinearMap ∘
          (fun x => cast (congrArg (fun u => (K.obj u).toGradedModule.carrier) p.symm) x) := by
      funext x
      rw [hf, edgeBetween_apply]
      rfl
    rw [he]
    exact (Equiv.cast _).bijective.comp (hbij.comp (Equiv.cast _).bijective)
  have hidem : ChainHomotopic (f.comp f) f := by
    have hw : π.app 0 w = v := by
      rw [← p]
      refine (app_vertex π k).trans ?_
      rw [hv]
      exact vertex_degLoop Z v
    obtain ⟨σ, -, hfaces⟩ := lift2 hlift (degPoint Z v) ![k, k, k] ![w, w, w]
      (fun i => by
        rw [face2_degPoint]
        fin_cases i <;> exact hv)
      (fun i j => by
        fin_cases i <;> fin_cases j <;> first | exact p | exact q)
      (fun j => by
        rw [vertexAt_degPoint]
        fin_cases j <;> exact hw)
    exact triangle K σ (hfaces 0) (hfaces 1) (hfaces 2) p q p q p q
  exact homotopic_id_of_idem (isoOfBijective f hfbij) hidem

/-- **Pardon §8.7.4 / §7.7**: Proof of `HF08MFDescentStatement` for any equivariant flow
category diagram, corner atlas, coherent orientation, and graded Novikov ring over `ℚ`. -/
theorem hf08MFDescentStatement_proved
    (E : EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (orient : CornerAtlas.EquivariantCoherentOrientation E A)
    (Γ : GradedActionGroup H) (G : GradedRingStr (NovikovRing ℚ Γ)) :
    HF08MFDescentStatement E A orient Γ G := by
  intro F π Ht e _hdeg hreg _hΓ hπ hres hlift _hhorn
  have hloop : ∀ (k : (mfResolutionSemiBase F).cell 1) (w : (mfResolutionSemiBase F).cell 0)
      (p : (mfResolutionSemiBase F).vertex k = w) (q : (mfResolutionSemiBase F).lastVertex k = w),
      (∃ v, π.app 1 k = degLoop Z v) →
      ChainHomotopic (edgeBetween Ht.toH0Diagram.obj Ht.toH0Diagram.edge k p q)
        (ChainMap.id (Ht.toH0Diagram.obj w)) :=
    fun k w p q hk => mf_resolution_loop F π hπ Ht e hres hreg hlift k w p q hk
  refine ⟨?_, fun H₁ H₂ c₁ c₂ => ?_⟩
  · obtain ⟨Hd, ⟨c⟩⟩ := exists_descent hlift hloop
    exact ⟨Hd, ⟨toDescent c⟩⟩
  · exact exists_unique_iso hlift (degTrivial_of_comparison hlift hloop (ofDescent c₁))
      (degTrivial_of_comparison hlift hloop (ofDescent c₂)) (ofDescent c₁) (ofDescent c₂)

/-- Companion to `hf08MFDescentStatement_proved`: any descended diagram of the MF resolution
automatically satisfies `FA.DegenerateEdgesTrivial`, feeding directly into
`hf08ActualContinuation_of_contractibleKan` in `Continuation.lean`. -/
theorem hf08MFDescent_degenerateEdgesTrivial
    (E : EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (orient : CornerAtlas.EquivariantCoherentOrientation E A)
    (Γ : GradedActionGroup H) (G : GradedRingStr (NovikovRing ℚ Γ))
    (F : MFResolutionFaceData (E := E) (A := A) (ω := orient) (R := ℚ))
    (π : SemiMap (mfResolutionSemiBase F) Z.toSemiBase)
    (Ht : DgNerveDiagram.{0, 1, 0} (mfResolutionSemiBase F) (NovikovRing ℚ Γ) G)
    (e : ∀ v : (mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ novikovSubmodule ℚ
        (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
    (hreg : DegenerateDiagonalRegular E A orient)
    (hπ : ∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    (hres : IsMFResolutionDiagram Ht e)
    (hlift : boundaryLifting π)
    (Hdiag : H0Diagram.{0, 0, 0} Z.toSemiBase (NovikovRing ℚ Γ) G)
    (c : DescentComparison π Ht Hdiag) :
    DegenerateEdgesTrivial Hdiag := by
  have hloop : ∀ (k : (mfResolutionSemiBase F).cell 1) (w : (mfResolutionSemiBase F).cell 0)
      (p : (mfResolutionSemiBase F).vertex k = w) (q : (mfResolutionSemiBase F).lastVertex k = w),
      (∃ v, π.app 1 k = degLoop Z v) →
      ChainHomotopic (edgeBetween Ht.toH0Diagram.obj Ht.toH0Diagram.edge k p q)
        (ChainMap.id (Ht.toH0Diagram.obj w)) :=
    fun k w p q hk => mf_resolution_loop F π hπ Ht e hres hreg hlift k w p q hk
  exact degenerateEdgesTrivial_of_degTrivial (degTrivial_of_comparison hlift hloop (ofDescent c))

end MFDescentMain

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation
end

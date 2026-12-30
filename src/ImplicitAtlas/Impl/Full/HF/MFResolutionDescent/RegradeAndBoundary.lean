import ImplicitAtlas.Impl.Full.HF.MFResolutionDescent.Comparison

/-!
# MF resolution descent: virtual lifts

Vanishing of the MF boundary complex on an atlas with empty boundary and construction of a closed
virtual chain lifting the MF fundamental cycle.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.HF.MFResolutionDescent

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.DgModule
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.DiagonalUnit
open ImplicitAtlas.Full.FA.DescentAlgebra
open ImplicitAtlas.Full.FA.TwistedRelations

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

end ImplicitAtlas.Full.HF.MFResolutionDescent
end

import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugBoundaryClass.Main
import ImplicitAtlas.Impl.Full.FA.SystemLift.Closed

/-!
# Pardon Def. 7.5.1, (7.5.1): extension of the signed chain system over one triple

The formal part of the extension step: the right hand side of (7.5.1) lifts along `bdArrow`
(all face and product maps of the augmented F-module factor through `augArrow`), the lift is a
cycle, and once its class agrees with the boundary part of a cycle of the cone representing the
signed fundamental class (`augBoundaryClass`), the interior chain can be corrected by it.
-/

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open AugBoundaryClass

namespace SignedLift

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

/-- Sum the actual pinned boundary pieces and transport back from degree one. -/
theorem liftBoundary (c : GeomContext) (relF bdF : FModule (SuperComplex c.R) c.P)
    (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (c.coh t)))
    (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (c.coh t)))
    (bdArrow : bdF ⟶ relF)
    (hp : ResolutionPinning.VirtualPinned c.data c.coh c.oc c.pc relF relIso bdF bdIso
      c.faces c.prods)
    (hsq : ∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (AugmentedFlow.augArrow (c.coh t)) (-t.vdim))
    (hsupp : ∀ t, relF.Supp t → c.F.X.Supp t)
    (lam : ∀ s : FlowTriple c.P, (relF.obj s).X (FreeResolution.cochainDegree s))
    (t : FlowTriple c.P)
    (hclosed : SystemLift.dd1 (relF.obj t) (FreeResolution.cochainDegree t + 1)
      (SystemLift.bdry relF lam t) = 0) :
    ∃ μ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1),
      SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t + 1) μ = 0 ∧
      ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom μ =
        SystemLift.bdry relF lam t := by
  letI : Fintype {i // Good c t i} := Fintype.ofFinite _
  let n := FreeResolution.cochainDegree t + 1
  let μ := unhat (bdIso t) n 1 (cd_succ_sub c t)
    (∑ i : {i // Good c t i}, coef c t i.1 • pieceX c relF relIso lam t i)
  have hμ : ((bdArrow.app t).f n).hom μ = SystemLift.bdry relF lam t := by
    have hi : Function.Injective (hat (relIso t) n 1 (cd_succ_sub c t)) :=
      Function.LeftInverse.injective (g := unhat (relIso t) n 1 (cd_succ_sub c t))
        (unhat_hat (relIso t) n 1 (cd_succ_sub c t))
    apply hi
    unfold μ
    rw [hat_arrow (bdIso t) (relIso t) (bdArrow.app t) _ (hsq t), hat_unhat,
      bdry_eq c relF lam hsupp t, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, hat_term c relF bdF relIso bdIso lam hp t i]
  refine ⟨μ, ?_, hμ⟩
  have inj : Function.Injective ((bdArrow.app t).f (n + 1)).hom := by
    intro x y e
    have hi : Function.Injective (hat (bdIso t) (n + 1) _ rfl) :=
      Function.LeftInverse.injective (g := unhat (bdIso t) (n + 1) _ rfl)
        (unhat_hat (bdIso t) (n + 1) _ rfl)
    apply hi
    apply augArrow_injective c t _
    rw [← hat_arrow (bdIso t) (relIso t) (bdArrow.app t) _ (hsq t),
      ← hat_arrow (bdIso t) (relIso t) (bdArrow.app t) _ (hsq t), e]
  apply inj
  rw [map_zero]
  have comm := congrArg (fun f => f.hom μ) ((bdArrow.app t).comm n (n + 1))
  change SystemLift.dd1 (relF.obj t) n (((bdArrow.app t).f n).hom μ) =
    ((bdArrow.app t).f (n + 1)).hom (SystemLift.dd1 (bdF.obj t) n μ) at comm
  rw [← comm, hμ]
  exact hclosed

open CochainComplex

/-- Pardon, Lemma 7.4.9, in the cochain convention: add a cone coboundary
to prescribe the first component, without changing the homology class. -/
theorem correct {R : Type} [CommRing R] {A B : HA.ComplexOf R} (f : A ⟶ B) (n : ℤ)
    (z : (mappingCone f).cycles n) (μ₀ μ : A.X (n + 1)) (x₀ : B.X n)
    (hz : ((mappingCone f).iCycles n).hom z =
      ((mappingCone.inl f).v (n + 1) n (by omega)).hom (-μ₀) +
        ((mappingCone.inr f).f n).hom x₀)
    (w : A.X n) (hw : μ = μ₀ + (A.d n (n + 1)).hom w) :
    ∃ (x : B.X n) (z' : (mappingCone f).cycles n),
      (B.d n (n + 1)).hom x = (f.f (n + 1)).hom μ ∧
      ((mappingCone f).iCycles n).hom z' =
        ((mappingCone.inl f).v (n + 1) n (by omega)).hom (-μ) +
          ((mappingCone.inr f).f n).hom x ∧
      ((mappingCone f).homologyπ n).hom z' = ((mappingCone f).homologyπ n).hom z := by
  let y := ((mappingCone.inl f).v n (n - 1) (by omega)).hom w
  let z' := z + ((mappingCone f).toCycles (n - 1) n).hom y
  let x := x₀ + (f.f n).hom w
  have hrep : ((mappingCone f).iCycles n).hom z' =
      ((mappingCone.inl f).v (n + 1) n (by omega)).hom (-μ) +
        ((mappingCone.inr f).f n).hom x := by
    have htc : ((mappingCone f).iCycles n).hom (((mappingCone f).toCycles (n - 1) n).hom y) =
        ((mappingCone f).d (n - 1) n).hom y :=
      congrArg (fun m => m.hom y) ((mappingCone f).toCycles_i (n - 1) n)
    have hd := cone_d_inl_inr f n (n - 1) (by omega) w 0
    simp only [map_zero, add_zero] at hd
    unfold z' x
    rw [map_add, htc, hz]
    unfold y
    rw [hd, hw, neg_add, map_add, map_add]
    abel
  refine ⟨x, z', ?_, hrep, ?_⟩
  · refine (cone_cycle f n μ x ?_).2
    rw [← hrep]
    exact congrArg (fun m => m.hom z') ((mappingCone f).iCycles_d n (n + 1))
  · have h0 : ((mappingCone f).homologyπ n).hom
        (((mappingCone f).toCycles (n - 1) n).hom y) = 0 :=
      congrArg (fun m => m.hom y) ((mappingCone f).toCycles_comp_homologyπ (n - 1) n)
    unfold z'
    rw [map_add, h0, add_zero]

end SignedLift

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem augBoundaryExtendSigned :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (ω : CornerAtlas.EquivariantCoherentOrientation F Atl)
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (_ : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
      (y : (subB.atlas t s').atlas.charts.space I)
      (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
      HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
        (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
    (_ : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (_ : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U) (sV : F.X.Strata V)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
      (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
      (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
      HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
        (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
    (_ : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
    (pc : ∀ t, AugmentedFlow.PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X),
      ResolutionPinning.FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
      ResolutionPinning.ProdData data coh oc pc d)
    (relF : FModule (SuperComplex R) P)
    (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
    (bdF : FModule (SuperComplex R) P)
    (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
    (bdArrow : bdF ⟶ relF),
    ResolutionPinning.VirtualPinned data coh oc pc relF relIso bdF bdIso faces prods →
    (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) →
    (∀ t, relF.Supp t → F.X.Supp t) →
    ∀ (val : ∀ (t : FlowTriple P) (h : F.X.Supp t),
      (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R)),
    (∀ (t : FlowTriple P) (h : F.X.Supp t), Function.Bijective (val t h) ∧
      ResolutionPinning.ConePinned data
          (FModule.Strata.top F.X t h)
          (Atl.atlas t (FModule.Strata.top F.X t h)).atlas
          (ω.O t (FModule.Strata.top F.X t h))
          (ω.isOrientation t (FModule.Strata.top F.X t h))
          (Resolution.incIdx e t (FModule.Strata.top F.X t h))
          (fun I => ⟨fun y => hc t (FModule.Strata.top F.X t h) I y.val,
            (hc t (FModule.Strata.top F.X t h) I).continuous.comp continuous_subtype_val⟩)
          (bdArrow.app t) (FreeResolution.cochainDegree t)
          (ResolutionPinning.augBdEmbed (coh t) (FModule.Strata.top F.X t h)
            ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (bdIso t)
            (FreeResolution.cochainDegree t) rfl)
          (ResolutionPinning.augRelEmbed (coh t) (FModule.Strata.top F.X t h)
            ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (relIso t)
            (FreeResolution.cochainDegree t) rfl)
          (val t h)) →
    ∀ (t : FlowTriple P) (h : F.X.Supp t)
      (lam : ∀ s : FlowTriple P, (relF.obj s).X (FreeResolution.cochainDegree s)),
    (∀ s : FlowTriple P, Relation.TransGen
        (fun s u : FlowTriple P => F.X.Supp s ∧
          ((∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u s v)) ∨
           (∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u v s)) ∨
           Nonempty (FaceDatum u s))) s t →
      ∀ hs : F.X.Supp s,
        SystemLift.dd1 (relF.obj s) (FreeResolution.cochainDegree s) (lam s) =
          SystemLift.bdry relF lam s ∧
        ∃ μ : (bdF.obj s).X (FreeResolution.cochainDegree s + 1),
          SystemLift.dd1 (bdF.obj s) (FreeResolution.cochainDegree s + 1) μ = 0 ∧
          ((bdArrow.app s).f (FreeResolution.cochainDegree s + 1)).hom μ =
            SystemLift.bdry relF lam s ∧
          (∃ z : (CochainComplex.mappingCone (bdArrow.app s)).cycles (FreeResolution.cochainDegree s),
            ((CochainComplex.mappingCone (bdArrow.app s)).iCycles (FreeResolution.cochainDegree s)).hom z =
              ((CochainComplex.mappingCone.inl (bdArrow.app s)).v (FreeResolution.cochainDegree s + 1)
                  (FreeResolution.cochainDegree s) (by omega)).hom (-(μ)) +
                ((CochainComplex.mappingCone.inr (bdArrow.app s)).f (FreeResolution.cochainDegree s)).hom (lam s) ∧
            val s hs (((CochainComplex.mappingCone (bdArrow.app s)).homologyπ
                (FreeResolution.cochainDegree s)).hom z) =
              (((s).vdim.negOnePow : ℤˣ) : ℤ) • GA.oneSection (ω.O s (FModule.Strata.top F.X s hs)) R (ω.ω s hs) (ω.ω_section s hs))) →
    ∃ (x : (relF.obj t).X (FreeResolution.cochainDegree t))
      (μ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1)),
      SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t + 1) μ = 0 ∧
      ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom μ = SystemLift.bdry relF lam t ∧
      SystemLift.dd1 (relF.obj t) (FreeResolution.cochainDegree t) x = SystemLift.bdry relF lam t ∧
      (∃ z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t),
        ((CochainComplex.mappingCone (bdArrow.app t)).iCycles (FreeResolution.cochainDegree t)).hom z =
          ((CochainComplex.mappingCone.inl (bdArrow.app t)).v (FreeResolution.cochainDegree t + 1)
              (FreeResolution.cochainDegree t) (by omega)).hom (-(μ)) +
            ((CochainComplex.mappingCone.inr (bdArrow.app t)).f (FreeResolution.cochainDegree t)).hom x ∧
        val t h (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
            (FreeResolution.cochainDegree t)).hom z) =
          (((t).vdim.negOnePow : ℤˣ) : ℤ) • GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h) (ω.ω_section t h)) := by
  intro Z P H _ F Atl B hB ω subB _ e hc hrestr hlevel R _ data hres hface hprod hseed coh oc pc
    faces prods relF relIso bdF bdIso bdArrow hpin hsq hsupp val hval t h lam hlow
  have hfin : ∀ s, Finite (FModule.Strata relF s) := by
    intro s
    have : Finite (FModule.Strata F.X s) := F.strataFinite s
    exact @Finite.of_injective (FModule.Strata relF s) (FModule.Strata F.X s) this
      (fun a : FModule.Strata relF s =>
        (⟨a.1, fun i => hsupp _ (a.2 i)⟩ : FModule.Strata F.X s))
      (fun a b e => by
        apply Subtype.ext
        exact congrArg (fun z : FModule.Strata F.X s => z.1) e)
  have hclosed : SystemLift.dd1 (relF.obj t) (FreeResolution.cochainDegree t + 1)
      (SystemLift.bdry relF lam t) = 0 := by
    refine SystemLift.d_bdry relF lam hfin t (fun _ _ hv hl hr => ?_) (fun _ hj hs => ?_)
    · exact ⟨(hlow _ (Relation.TransGen.single
          ⟨hsupp _ hl, Or.inl ⟨_, hsupp _ hr, ⟨SystemLift.prodData hv⟩⟩⟩) (hsupp _ hl)).1,
        (hlow _ (Relation.TransGen.single
          ⟨hsupp _ hr, Or.inr (Or.inl ⟨_, hsupp _ hl, ⟨SystemLift.prodData hv⟩⟩)⟩)
          (hsupp _ hr)).1⟩
    · exact (hlow _ (Relation.TransGen.single
        ⟨hsupp _ hs, Or.inr (Or.inr ⟨SystemLift.faceData hj⟩)⟩) (hsupp _ hs)).1

  let ctx : GeomContext :=
    { Z := Z, P := P, H := H, F := F, Atl := Atl, B := B, ω := ω, subB := subB, e := e, hc := hc,
      restriction := hrestr, level := hlevel, R := R, data := data, hc_restr := hres,
      hc_face := hface, hc_prod := hprod, coh := coh, oc := oc, pc := pc, faces := faces,
      prods := prods }
  obtain ⟨μ, hdμ, hμ⟩ := SignedLift.liftBoundary ctx relF bdF relIso bdIso bdArrow hpin hsq
    hsupp lam t hclosed
  -- a cycle of the cone representing the signed fundamental class
  obtain ⟨c, hc'⟩ := (hval t h).1.2
    ((((t).vdim.negOnePow : ℤˣ) : ℤ) •
      GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h) (ω.ω_section t h))
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
      (FreeResolution.cochainDegree t))) c
  obtain ⟨a, ha⟩ : ∃ v, v = ((CochainComplex.mappingCone.fst (bdArrow.app t)).1.v (FreeResolution.cochainDegree t) ((FreeResolution.cochainDegree t) + 1) rfl).hom
    (((CochainComplex.mappingCone (bdArrow.app t)).iCycles (FreeResolution.cochainDegree t)).hom z) := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ v, v = ((CochainComplex.mappingCone.snd (bdArrow.app t)).v (FreeResolution.cochainDegree t) (FreeResolution.cochainDegree t) (add_zero _)).hom
    (((CochainComplex.mappingCone (bdArrow.app t)).iCycles (FreeResolution.cochainDegree t)).hom z) := ⟨_, rfl⟩
  have hzdec : ((CochainComplex.mappingCone (bdArrow.app t)).iCycles (FreeResolution.cochainDegree t)).hom z =
      ((CochainComplex.mappingCone.inl (bdArrow.app t)).v ((FreeResolution.cochainDegree t) + 1) (FreeResolution.cochainDegree t) (by omega)).hom a +
        ((CochainComplex.mappingCone.inr (bdArrow.app t)).f (FreeResolution.cochainDegree t)).hom x0 := by
    have e0 := CochainComplex.mappingCone.id_X (bdArrow.app t) (FreeResolution.cochainDegree t) ((FreeResolution.cochainDegree t) + 1) rfl
    have e' := congrArg (fun m => m.hom (((CochainComplex.mappingCone (bdArrow.app t)).iCycles (FreeResolution.cochainDegree t)).hom z)) e0
    rw [ha, hx0]
    exact e'.symm
  have hzμ : ((CochainComplex.mappingCone (bdArrow.app t)).iCycles (FreeResolution.cochainDegree t)).hom z =
      ((CochainComplex.mappingCone.inl (bdArrow.app t)).v ((FreeResolution.cochainDegree t) + 1) (FreeResolution.cochainDegree t) (by omega)).hom (-(-a)) +
        ((CochainComplex.mappingCone.inr (bdArrow.app t)).f (FreeResolution.cochainDegree t)).hom x0 := by
    rw [neg_neg]
    exact hzdec
  obtain ⟨w, hw⟩ := augBoundaryClass Atl B hB ω subB e hc hrestr hlevel data hres hface hprod
    hseed coh oc pc faces prods relF relIso bdF bdIso bdArrow hpin hsq hsupp val hval t h lam hlow
    μ hdμ hμ z (-a) x0 hzμ (by rw [hz]; exact hc')

  obtain ⟨x, z', hdx, hrep, hclass⟩ := SignedLift.correct (bdArrow.app t)
    (FreeResolution.cochainDegree t) z (-a) μ x0 hzμ w hw
  refine ⟨x, μ, hdμ, hμ, hdx.trans hμ, z', hrep, ?_⟩
  rw [hclass, hz]
  exact hc'

end ImplicitAtlas.Full.FA.AugmentedCoherence

end

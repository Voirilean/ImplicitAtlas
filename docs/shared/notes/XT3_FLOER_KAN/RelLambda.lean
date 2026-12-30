import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugCone.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugBoundarySigned.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugLambdaInduct.Step
import ImplicitAtlas.Impl.Full.FA.ResolutionKan.RelLift

/-!
# Relative signed augmented chain system (Pardon, Definition 7.5.3(iv) / Prop. 7.5.5)

Extends a prescribed `H`-invariant chain system `(lam₀, mu₀, coneIso₀)` given on a
downward-closed, `H`-invariant subset `S` of flow triples (such as proper faces `t.n < n`
of `Δⁿ`) to a full `H`-invariant chain system `(c, mu, coneIso)` on all flow triples,
under `∀ g : H, Even (F.gen.gr g)`.
-/

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionKan

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.SystemLift ImplicitAtlas.Full.FA.Resolution
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugLambdaInduct
open scoped Classical

/-- Relative version of `AugmentedCoherence.chainSystemSigned`: extends a given `H`-invariant
signed chain system `(lam₀, mu₀, coneIso₀)` on a downward-closed, `H`-invariant set `S` of
triples to all triples, when `∀ g : H, Even (F.gen.gr g)`. -/
theorem chainSystemSigned_rel :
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
    (bdArrow : bdF ⟶ relF)
    (relA : ∀ (g : H) (t : FlowTriple P), relF.obj t ⟶ relF.obj (F.gen.triple g t)),
    ResolutionPinning.VirtualPinned data coh oc pc relF relIso bdF bdIso faces prods →
    (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) →
    (∀ t, relF.Supp t → F.X.Supp t) →
    (∀ g t, ResolutionPinning.IsPinnedAct Atl (Resolution.incIdx e) hc data coh g t
      (relIso t) (relIso (F.gen.triple g t)) (relA g t)) →
    (∀ t, HEq (relA 1 t) (𝟙 (relF.obj t))) →
    (∀ g h t, HEq (relA (g * h) t) (relA h t ≫ relA g (F.gen.triple h t))) →
    (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
      relF.toFModuleData.faceMap d ≫ relA g T = relA g U ≫ relF.toFModuleData.faceMap d') →
    (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
      relF.toFModuleData.prodMap d ≫ relA g T =
        (relA g U ⊗ relA g V) ≫ relF.toFModuleData.prodMap d') →
    ∀ (S : FlowTriple P → Prop)
      (_ : ∀ g t, S (F.gen.triple g t) ↔ S t)
      (_ : ∀ T A B, ProdDatum T A B → S T → S A ∧ S B)
      (_ : ∀ T X, FaceDatum T X → S T → S X)
      (lam₀ : ∀ t, (relF.obj t).X (FreeResolution.cochainDegree t))
      (mu₀ : ∀ t, (bdF.obj t).X (FreeResolution.cochainDegree t + 1))
      (coneIso₀ : ∀ (t : FlowTriple P) (h : F.X.Supp t),
        (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) ≅
          ModuleCat.of R ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R)),
      ((∀ g : H, Even (F.gen.gr g)) ∨ (2 : R) = 0 ∨
        (∀ (t : FlowTriple P) (h : F.X.Supp t), S t → (∀ x, ω.ω t h x = 0) → lam₀ t = 0)) →
      (∀ g t, S t → HEq (((relA g t).f (FreeResolution.cochainDegree t)).hom (lam₀ t))
        (lam₀ (F.gen.triple g t))) →
      (∀ t, S t → dd1 (bdF.obj t) (FreeResolution.cochainDegree t + 1) (mu₀ t) = 0) →
      (∀ t, S t → dd1 (relF.obj t) (FreeResolution.cochainDegree t) (lam₀ t) = bdry relF lam₀ t) →
      (∀ t, S t → ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom (mu₀ t) =
        bdry relF lam₀ t) →
      (∀ (t : FlowTriple P) (h : F.X.Supp t), S t →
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
          (coneIso₀ t h).hom.hom) →
      (∀ (t : FlowTriple P) (h : F.X.Supp t), S t →
        IsClass (bdArrow.app t) (FreeResolution.cochainDegree t) (coneIso₀ t h).hom.hom
          (sgn t • one ω t h) (lam₀ t) (mu₀ t)) →
    ∃ (c : Resolution.ChainSystemData relF FreeResolution.cochainDegree)
      (mu : ∀ t, (bdF.obj t).X (FreeResolution.cochainDegree t + 1))
      (coneIso : ∀ (t : FlowTriple P) (h : F.X.Supp t),
        (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) ≅
          ModuleCat.of R ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R)),
      (∀ t, S t → c.chain t = lam₀ t) ∧
      (∀ t, S t → mu t = mu₀ t) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t), S t → coneIso t h = coneIso₀ t h) ∧
      (∀ g t, HEq (((relA g t).f (FreeResolution.cochainDegree t)).hom (c.chain t))
        (c.chain (F.gen.triple g t))) ∧
      (∀ t, ((bdF.obj t).d (FreeResolution.cochainDegree t + 1)
        (FreeResolution.cochainDegree t + 1 + 1)).hom (mu t) = 0) ∧
      (∀ t, ((relF.obj t).d (FreeResolution.cochainDegree t)
          (FreeResolution.cochainDegree t + 1)).hom (c.chain t) =
        ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom (mu t)) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t),
        ∃ z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t),
          ((CochainComplex.mappingCone (bdArrow.app t)).iCycles
              (FreeResolution.cochainDegree t)).hom z =
            ((CochainComplex.mappingCone.inl (bdArrow.app t)).v (FreeResolution.cochainDegree t + 1)
                (FreeResolution.cochainDegree t) (by omega)).hom (-(mu t)) +
              ((CochainComplex.mappingCone.inr (bdArrow.app t)).f
                (FreeResolution.cochainDegree t)).hom (c.chain t) ∧
          (coneIso t h).hom.hom (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
              (FreeResolution.cochainDegree t)).hom z) =
            (((t).vdim.negOnePow : ℤˣ) : ℤ) • GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R
              (ω.ω t h) (ω.ω_section t h)) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t),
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
          (coneIso t h).hom.hom) := by
  intro Z P H _ F Atl B hB ω subB _ e hc hres hlevel R _ data hrestr hfaceI hprodI hbar
    coh oc pc faces prods relF relIso bdF bdIso bdArrow relA hvirt harrow hsupp hpinned
    hone hmul hfaceNat hprodNat S hS_act hS_prod hS_face lam₀ mu₀ coneIso₀ hpar
    hlam₀_inv hmu₀_d hlam₀_d hmu₀_arrow hcone₀_pin hpair₀
  choose val hval using
    (@augConePinned Z P H _ F Atl B hB ω subB _ e hc hres hlevel R _ data hrestr hfaceI
      hprodI hbar coh oc pc relF relIso bdF bdIso bdArrow harrow)
  have hstep := @augBoundaryExtendSigned Z P H _ F Atl B hB ω subB _ e hc hres hlevel R _ data
    hrestr hfaceI hprodI hbar coh oc pc faces prods relF relIso bdF bdIso bdArrow hvirt
    harrow hsupp val (fun t h => ⟨(hval t h).1, (hval t h).2.1⟩)
  have hfin : ∀ t, Finite (FModule.Strata relF t) := fun t =>
    @Finite.of_injective (FModule.Strata relF t) (FModule.Strata F.X t) (F.strataFinite t)
      (fun s => ⟨s.1, fun i => hsupp _ (s.2 i)⟩)
      (fun a b h => Subtype.ext (congrArg (fun u : FModule.Strata F.X t => u.1) h))
  let Yrel : ∀ r : FlowTriple P, (∀ s, (relF.obj s).X (deg s)) → (relF.obj r).X (deg r) :=
    fun r lam =>
      if S r then lam₀ r
      else if Vanish ω r ∧ bdry relF lam r = 0 then 0
      else if h : ∃ x, Sol ω bdArrow val r lam x then h.choose else 0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ∀ t, (relF.obj t).X (deg t), Λ = fam F relF relA Yrel := ⟨_, rfl⟩
  have hΛequiv : ∀ (g : H) (t : FlowTriple P),
      Λ (F.gen.triple g t) = gpush F.gen relA g t (Λ t) := fun g t => by
    rw [hΛ]
    exact fam_equiv F relF relA Yrel hmul g t
  have hΛorep : ∀ r : FlowTriple P, orep F.gen r = r →
      Λ r = Yrel r (fun s => if muX F s < muX F r then Λ s else 0) := fun r hr => by
    rw [hΛ]
    exact fam_orep F relF relA Yrel hmul hone r hr
  have hΛS : ∀ t : FlowTriple P, S t → Λ t = lam₀ t := by
    intro t htS
    obtain ⟨r, hr, g, hg⟩ : ∃ r, orep F.gen r = r ∧ ∃ g : H, F.gen.triple g r = t :=
      ⟨orep F.gen t, orep_orep F.gen t, gel F.gen t, gel_spec F.gen t⟩
    subst hg
    have hrS : S r := (hS_act g r).mp htS
    have hΛr : Λ r = lam₀ r := (hΛorep r hr).trans (if_pos hrS)
    rw [hΛequiv g r, hΛr]
    apply eq_of_heq
    rw [gpush_apply]
    exact (cst_heq _ _).trans (hlam₀_inv g r hrS)
  have hcone_eq : ∀ (t : FlowTriple P) (h : F.X.Supp t), S t →
      (coneIso₀ t h).hom.hom = val t h := fun t h htS =>
    (hval t h).2.2 (coneIso₀ t h).hom.hom (hcone₀_pin t h htS)
  have hΛ_van : (∀ (t : FlowTriple P) (h : F.X.Supp t), S t → (∀ x, ω.ω t h x = 0) → lam₀ t = 0) →
      ∀ t, Vanish ω t → Λ t = 0 := by
    intro hlam₀z t
    refine (InvImage.wf (muX F) Nat.lt_wfRel.wf).induction
      (C := fun t => Vanish ω t → Λ t = 0) t fun t IH hvt => ?_
    change ∀ s, muX F s < muX F t → Vanish ω s → Λ s = 0 at IH
    by_cases htS : S t
    · rw [hΛS t htS]
      by_cases hts : F.X.Supp t
      · exact hlam₀z t hts htS (hvt hts)
      · exact zero_obj hsupp hts _
    · obtain ⟨r, hr, g, hg⟩ : ∃ r, orep F.gen r = r ∧ ∃ g : H, F.gen.triple g r = t :=
        ⟨orep F.gen t, orep_orep F.gen t, gel F.gen t, gel_spec F.gen t⟩
      subst hg
      have hrnot : ¬ S r := fun hrS => htS ((hS_act g r).mpr hrS)
      have hvr : Vanish ω r := vanish_of_act ω g r hvt
      have hbd0 : bdry relF (fun s => if muX F s < muX F r then Λ s else 0) r = 0 := by
        rw [bdry_trunc hsupp r r Λ le_rfl]
        exact bdry_vanish ω hsupp r Λ hvr (fun s hs hvs =>
          IH s (by rw [muX_triple]; exact hs) hvs)
      have hΛr : Λ r = 0 := by
        rw [hΛorep r hr]
        dsimp only [Yrel]
        rw [if_neg hrnot, if_pos ⟨hvr, hbd0⟩]
      rw [hΛequiv g r, hΛr, map_zero]
  have main : ∀ t : FlowTriple P, Sol ω bdArrow val t Λ (Λ t) := by
    intro t
    refine (InvImage.wf (muX F) Nat.lt_wfRel.wf).induction
      (C := fun t => Sol ω bdArrow val t Λ (Λ t)) t (fun t IH => ?_)
    change ∀ s, muX F s < muX F t → Sol ω bdArrow val s Λ (Λ s) at IH
    by_cases htS : S t
    · have hbd : bdry relF lam₀ t = bdry relF Λ t := by
        refine bdry_congr relF lam₀ Λ t relF.Supp
          (fun s hs => ⟨eq_zero_of_not_supp relF hs _, eq_zero_of_not_supp relF hs _⟩)
          (fun k x hv _ _ => ?_) (fun j hj _ => ?_)
        · have hlr := hS_prod t _ _ (prodData hv) htS
          exact ⟨(hΛS _ hlr.1).symm, (hΛS _ hlr.2).symm⟩
        · have hfa := hS_face t _ (faceData hj) htS
          exact (hΛS _ hfa).symm
      rw [hΛS t htS]
      refine ⟨(hlam₀_d t htS).trans hbd, fun hs => ⟨mu₀ t, hmu₀_d t htS,
        (hmu₀_arrow t htS).trans hbd, ?_⟩⟩
      have hpair := hpair₀ t hs htS
      rw [hcone_eq t hs htS] at hpair
      exact hpair
    · obtain ⟨r, hr, g, hg⟩ : ∃ r, orep F.gen r = r ∧ ∃ g : H, F.gen.triple g r = t :=
        ⟨orep F.gen t, orep_orep F.gen t, gel F.gen t, gel_spec F.gen t⟩
      subst hg
      have hrnot : ¬ S r := fun hrS => htS ((hS_act g r).mpr hrS)
      have IHr : ∀ s, muX F s < muX F r → Sol ω bdArrow val s Λ (Λ s) := fun s hs =>
        IH s (by rw [muX_triple]; exact hs)
      have Pr : Sol ω bdArrow val r Λ (Λ r) := by
        obtain ⟨lam, hlamdef⟩ : ∃ lam : ∀ s, (relF.obj s).X (deg s),
            lam = fun s => if muX F s < muX F r then Λ s else 0 := ⟨_, rfl⟩
        have hΛr : Λ r = Yrel r lam := by rw [hlamdef]; exact hΛorep r hr
        have htr : ∀ u, muX F u ≤ muX F r → bdry relF lam u = bdry relF Λ u := fun u hu => by
          rw [hlamdef]
          exact bdry_trunc hsupp r u Λ hu
        have hlam : ∀ s, muX F s < muX F r → lam s = Λ s := fun s hs => by
          rw [hlamdef]
          exact if_pos hs
        by_cases hvb : Vanish ω r ∧ bdry relF lam r = 0
        · have hΛ0 : Λ r = 0 := by
            rw [hΛr]; dsimp only [Yrel]; rw [if_neg hrnot, if_pos hvb]
          rw [hΛ0]
          exact sol_zero ω bdArrow val hvb.1 ((htr r le_rfl).symm.trans hvb.2)
        · by_cases hrs : F.X.Supp r
          · have hex : ∃ x, Sol ω bdArrow val r lam x := by
              obtain ⟨x, μ, h1, h2, h3, h4⟩ := hstep r hrs lam (fun s hsr hs => by
                have hm := muX_trans F hsr
                obtain ⟨μ, k1, k2, k3⟩ := (IHr s hm).2 hs
                have hd := (IHr s hm).1
                rw [hlam s hm, htr s hm.le]
                exact ⟨hd, μ, k1, k2, k3⟩)
              exact ⟨x, h3, fun _ => ⟨μ, h1, h2, h4⟩⟩
            have hsp : Sol ω bdArrow val r lam (Λ r) := by
              rw [hΛr]
              dsimp only [Yrel]
              rw [if_neg hrnot, if_neg hvb, dif_pos hex]
              exact hex.choose_spec
            exact sol_congr ω bdArrow val (htr r le_rfl) hsp
          · refine ⟨?_, fun h => absurd h hrs⟩
            exact (zero_obj hsupp hrs _).trans (zero_obj hsupp hrs _).symm
      have hbg : bdry relF Λ (F.gen.triple g r) = gpush1 F.gen relA g r (bdry relF Λ r) := by
        refine bdry_push_general F.gen relA hfin hprodNat hfaceNat Λ hΛequiv g r ?_
        rcases hpar with heven | h2 | hlam₀z
        · exact Or.inl (heven g)
        · exact Or.inr (Or.inl h2)
        · by_cases he : ∀ h : H, Even (F.gen.gr h)
          · exact Or.inl (he g)
          · right; right
            have hodd : ∃ h : H, Odd (F.gen.gr h) := by
              push_neg at he
              obtain ⟨h, hh⟩ := he
              exact ⟨h, Int.not_even_iff_odd.mp hh⟩
            exact bdry_odd ω hsupp hodd r Λ (fun s _ hvs => hΛ_van hlam₀z s hvs)
      rw [hΛequiv g r]
      exact sol_transport ω bdArrow val relA g r Λ (Λ r) hbg Pr (fun hr' h' =>
        @augActionClass Z P H _ F Atl B hB ω subB _ e hc hres hlevel
          R _ data hrestr hfaceI hprodI hbar coh oc pc relF relIso bdF bdIso bdArrow relA harrow
          hpinned hone hmul val hval g r hr' h')
  have hfinsupp : ∀ (t : FlowTriple P) (k : ℕ),
      (Function.support fun m : MiddleIndexR t k => pTerm relF Λ t k ⟨_, m.2⟩).Finite := by
    intro t k
    have hinj : Function.Injective (fun m : MiddleIndexR t k => (⟨_, m.2⟩ : P.total)) := by
      rintro ⟨h, q⟩ ⟨h', q'⟩ e
      have := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      subst this
      rfl
    exact ((Br_finite relF hfin t).preimage hinj.injOn).subset fun m hm =>
      pTerm_ne_mem_Br relF Λ hm
  obtain ⟨prods', hprods'⟩ : ∃ prods' : ∀ (t : FlowTriple P) (k : ℕ),
      MiddleIndexR t k →₀ (relF.obj t).X (deg t + 1),
      ∀ t k m, prods' t k m = pTerm relF Λ t k ⟨_, m.2⟩ :=
    ⟨fun t k => Finsupp.ofSupportFinite _ (hfinsupp t k), fun _ _ _ => rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : Resolution.ChainSystemData relF FreeResolution.cochainDegree,
      c'.chain = Λ := by
    refine ⟨{
      chain := Λ
      products := prods'
      products_mem := fun t k m hm => ?_
      faces := fun t j => fTerm relF Λ t j
      faces_mem := fun t j h => dif_neg h
      boundary := fun t => ?_
      products_eq := fun hd t k q hl hr => ?_
      faces_eq := fun hd t k h0 hn => ?_ }, rfl⟩
    · have hne : pTerm relF Λ t k ⟨_, m.2⟩ ≠ 0 := by
        have := Finsupp.mem_support_iff.1 hm
        rwa [hprods' t k m] at this
      have hv := (pTerm_ne relF Λ hne).1
      exact ⟨hv.left, hv.right⟩
    · refine (main t).1.trans (sys_eq_bdry relF Λ t (prods' t) _ (fun k _ m => ?_)
        (fun j _ => rfl)).symm
      exact hprods' t k m
    · have e' := pTerm_datum relF Λ (⟨k, q, hl, hr, rfl, rfl⟩ : ProdDatum t _ _)
        (hd.prod t k q hl hr)
      refine (hprods' t k _).trans (Eq.trans ?_ (e'.trans ?_))
      · rfl
      · rw [P2_apply]
        simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
    · have e' := fTerm_datum relF Λ (⟨k, h0, hn, rfl⟩ : FaceDatum t _) (hd.face t k h0 hn)
      refine e'.trans ?_
      simp only [F1, FModuleData.faceMap, eqToHom_refl, Category.id_comp]
      rfl
  have mu_ex : ∀ t : FlowTriple P, ∃ μ : (bdF.obj t).X (deg t + 1),
      (S t → μ = mu₀ t) ∧
      dd1 (bdF.obj t) (deg t + 1) μ = 0 ∧
      dd1 (relF.obj t) (deg t) (Λ t) = ((bdArrow.app t).f (deg t + 1)).hom μ ∧
      ∀ h : F.X.Supp t, IsClass (bdArrow.app t) (deg t) (val t h) (sgn t • one ω t h) (Λ t) μ := by
    intro t
    by_cases htS : S t
    · have hbd : bdry relF lam₀ t = bdry relF Λ t := by
        refine bdry_congr relF lam₀ Λ t relF.Supp
          (fun s hs => ⟨eq_zero_of_not_supp relF hs _, eq_zero_of_not_supp relF hs _⟩)
          (fun k x hv _ _ => ?_) (fun j hj _ => ?_)
        · have hlr := hS_prod t _ _ (prodData hv) htS
          exact ⟨(hΛS _ hlr.1).symm, (hΛS _ hlr.2).symm⟩
        · have hfa := hS_face t _ (faceData hj) htS
          exact (hΛS _ hfa).symm
      refine ⟨mu₀ t, fun _ => rfl, hmu₀_d t htS, ?_, fun hs => ?_⟩
      · rw [hΛS t htS, hlam₀_d t htS, hmu₀_arrow t htS]
      · rw [hΛS t htS, ← hcone_eq t hs htS]
        exact hpair₀ t hs htS
    · by_cases h : F.X.Supp t
      · obtain ⟨μ, k1, k2, k3⟩ := (main t).2 h
        exact ⟨μ, fun hs => absurd hs htS, k1, (main t).1.trans k2.symm, fun _ => k3⟩
      · refine ⟨0, fun hs => absurd hs htS, by rw [map_zero], ?_, fun h' => absurd h' h⟩
        exact (zero_obj hsupp h _).trans (zero_obj hsupp h _).symm
  choose mu hmu using mu_ex
  let coneIso : ∀ (t : FlowTriple P) (h : F.X.Supp t),
      (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) ≅
        ModuleCat.of R ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R) :=
    fun t h => (LinearEquiv.ofBijective (val t h) (hval t h).1).toModuleIso
  refine ⟨c', mu, coneIso, ?_, fun t ht => (hmu t).1 ht, ?_, ?_⟩
  · intro t ht
    rw [hc']
    exact hΛS t ht
  · intro t h htS
    apply Iso.ext
    apply ModuleCat.hom_ext
    exact (hcone_eq t h htS).symm
  · rw [hc']
    refine ⟨fun g t => ?_, fun t => (hmu t).2.1, fun t => (hmu t).2.2.1, fun t h => (hmu t).2.2.2 h,
      fun t h => (hval t h).2.1⟩
    show HEq (((relA g t).f (deg t)).hom (Λ t)) (Λ (F.gen.triple g t))
    rw [hΛequiv g t, gpush_apply]
    exact (cst_heq _ _).symm

end ImplicitAtlas.Full.FA.ResolutionKan
end

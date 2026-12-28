import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugLambdaInduct.Step
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

/-!
# Construction of the `H`-invariant chain system `(λ, μ)` and of `coneIso`
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.SystemLift ImplicitAtlas.Full.FA.Resolution
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugLambdaInduct
open scoped Classical

theorem augLambdaInduct :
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
          (val t h) ∧
      ∀ val' : (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R),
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
            val' → val' = val t h) →
    (∀ (t : FlowTriple P) (h : F.X.Supp t)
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
            (((t).vdim.negOnePow : ℤˣ) : ℤ) • GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h) (ω.ω_section t h))) →
    ∃ (c : Resolution.ChainSystemData relF FreeResolution.cochainDegree)
      (mu : ∀ t, (bdF.obj t).X (FreeResolution.cochainDegree t + 1))
      (coneIso : ∀ (t : FlowTriple P) (h : F.X.Supp t),
        (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) ≅
          ModuleCat.of R ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R)),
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
            (((t).vdim.negOnePow : ℤˣ) : ℤ) • GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h)
              (ω.ω_section t h)) ∧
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
          (coneIso t h).hom.hom) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t), (∀ x, ω.ω t h x = 0) → c.chain t = 0)
    := by
  intro Z P H _ F Atl B hB ω subB _ e hc hres hlevel R _ data hrestr hfaceI hprodI hbar coh oc pc
    faces prods relF relIso bdF bdIso bdArrow relA hvirt harrow hsupp hpinned hone hmul hfaceNat
    hprodNat val hval hstep
  have hfin : ∀ t, Finite (FModule.Strata relF t) := fun t =>
    @Finite.of_injective (FModule.Strata relF t) (FModule.Strata F.X t) (F.strataFinite t)
      (fun s => ⟨s.1, fun i => hsupp _ (s.2 i)⟩)
      (fun a b h => Subtype.ext (congrArg (fun u : FModule.Strata F.X t => u.1) h))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ∀ t, (relF.obj t).X (deg t),
      Λ = fam F relF relA (Y ω bdArrow val) := ⟨_, rfl⟩
  have hΛequiv : ∀ (g : H) (t : FlowTriple P),
      Λ (F.gen.triple g t) = gpush F.gen relA g t (Λ t) := fun g t => by
    rw [hΛ]
    exact fam_equiv F relF relA (Y ω bdArrow val) hmul g t
  have hΛorep : ∀ r : FlowTriple P, orep F.gen r = r →
      Λ r = Y ω bdArrow val r (fun s => if muX F s < muX F r then Λ s else 0) := fun r hr => by
    rw [hΛ]
    exact fam_orep F relF relA (Y ω bdArrow val) hmul hone r hr
  have main : ∀ t : FlowTriple P,
      Sol ω bdArrow val t Λ (Λ t) ∧ (Vanish ω t → Λ t = 0) := by
    intro t
    refine (InvImage.wf (muX F) Nat.lt_wfRel.wf).induction
      (C := fun t => Sol ω bdArrow val t Λ (Λ t) ∧ (Vanish ω t → Λ t = 0)) t (fun t IH => ?_)
    change ∀ s, muX F s < muX F t → Sol ω bdArrow val s Λ (Λ s) ∧ (Vanish ω s → Λ s = 0) at IH
    obtain ⟨r, hr, g, hg⟩ : ∃ r, orep F.gen r = r ∧ ∃ g : H, F.gen.triple g r = t :=
      ⟨orep F.gen t, orep_orep F.gen t, gel F.gen t, gel_spec F.gen t⟩
    subst hg
    have IHr : ∀ s, muX F s < muX F r →
        Sol ω bdArrow val s Λ (Λ s) ∧ (Vanish ω s → Λ s = 0) := fun s hs =>
      IH s (by rw [muX_triple]; exact hs)
    have Pr : Sol ω bdArrow val r Λ (Λ r) ∧ (Vanish ω r → Λ r = 0) := by
      obtain ⟨lam, hlamdef⟩ : ∃ lam : ∀ s, (relF.obj s).X (deg s),
          lam = fun s => if muX F s < muX F r then Λ s else 0 := ⟨_, rfl⟩
      have hΛr : Λ r = Y ω bdArrow val r lam := by rw [hlamdef]; exact hΛorep r hr
      have htr : ∀ u, muX F u ≤ muX F r → bdry relF lam u = bdry relF Λ u := fun u hu => by
        rw [hlamdef]
        exact bdry_trunc hsupp r u Λ hu
      have hlam : ∀ s, muX F s < muX F r → lam s = Λ s := fun s hs => by
        rw [hlamdef]
        exact if_pos hs
      by_cases hV : Vanish ω r
      · have h0 : Λ r = 0 := by rw [hΛr]; exact Y_vanish ω bdArrow val lam hV
        have hb : bdry relF Λ r = 0 := by
          rw [← htr r le_rfl]
          exact bdry_vanish ω hsupp r lam hV
            (fun s hs hVs => by rw [hlam s hs]; exact (IHr s hs).2 hVs)
        refine ⟨?_, fun _ => h0⟩
        rw [h0]
        exact sol_zero ω bdArrow val hV hb
      · have hrs : F.X.Supp r := supp_of_not_vanish ω hV
        have hex : ∃ x, Sol ω bdArrow val r lam x := by
          obtain ⟨x, μ, h1, h2, h3, h4⟩ := hstep r hrs lam (fun s hsr hs => by
            have hm := muX_trans F hsr
            obtain ⟨μ, k1, k2, k3⟩ := (IHr s hm).1.2 hs
            have hd := (IHr s hm).1.1
            rw [hlam s hm, htr s hm.le]
            exact ⟨hd, μ, k1, k2, k3⟩)
          exact ⟨x, h3, fun _ => ⟨μ, h1, h2, h4⟩⟩
        have hsp := Y_spec ω bdArrow val hV hex
        rw [← hΛr] at hsp
        exact ⟨sol_congr ω bdArrow val (htr r le_rfl) hsp, fun h => absurd h hV⟩
    have hbg : bdry relF Λ (F.gen.triple g r) = gpush1 F.gen relA g r (bdry relF Λ r) := by
      by_cases hodd : ∃ h : H, Odd (F.gen.gr h)
      · rw [bdry_odd ω hsupp hodd r Λ (fun s hs => (IHr s hs).2),
          bdry_odd ω hsupp hodd _ Λ (fun s hs => (IH s hs).2), map_zero]
      · have heven : Even (F.gen.gr g) := Int.not_odd_iff_even.1 (fun h => hodd ⟨g, h⟩)
        exact bdry_push (ρ := F.gen) (Q := relF) (actQ := relA) (hfin := hfin) (hprod := hprodNat)
          (hface := hfaceNat) (F := Λ) (hF := hΛequiv) g heven r
    refine ⟨?_, fun h => ?_⟩
    · rw [hΛequiv g r]
      exact sol_transport ω bdArrow val relA g r Λ (Λ r) hbg Pr.1 (fun hr' h' =>
        @augActionClass Z P H _ F Atl B hB ω subB _ e hc hres hlevel
          R _ data hrestr hfaceI hprodI hbar coh oc pc relF relIso bdF bdIso bdArrow relA harrow
          hpinned hone hmul val hval g r hr' h')
    · rw [hΛequiv g r, Pr.2 (vanish_of_act ω g r h), map_zero]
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
    · refine (main t).1.1.trans (sys_eq_bdry relF Λ t (prods' t) _ (fun k _ m => ?_)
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
      dd1 (bdF.obj t) (deg t + 1) μ = 0 ∧
      dd1 (relF.obj t) (deg t) (Λ t) = ((bdArrow.app t).f (deg t + 1)).hom μ ∧
      ∀ h : F.X.Supp t, IsClass (bdArrow.app t) (deg t) (val t h) (sgn t • one ω t h) (Λ t) μ := by
    intro t
    by_cases h : F.X.Supp t
    · obtain ⟨μ, k1, k2, k3⟩ := (main t).1.2 h
      exact ⟨μ, k1, (main t).1.1.trans k2.symm, fun _ => k3⟩
    · refine ⟨0, by rw [map_zero], ?_, fun h' => absurd h' h⟩
      exact (zero_obj hsupp h _).trans (zero_obj hsupp h _).symm
  choose mu hmu using mu_ex
  refine ⟨c', mu, fun t h => (LinearEquiv.ofBijective (val t h) (hval t h).1).toModuleIso, ?_⟩
  rw [hc']
  refine ⟨fun g t => ?_, fun t => (hmu t).1, fun t => (hmu t).2.1, fun t h => (hmu t).2.2 h,
    fun t h => (hval t h).2.1,
    fun t h h0 => (main t).2 (fun _ y => h0 y)⟩
  show HEq (((relA g t).f (deg t)).hom (Λ t)) (Λ (F.gen.triple g t))
  rw [hΛequiv g t, gpush_apply]
  exact (cst_heq _ _).symm

end ImplicitAtlas.Full.FA.AugmentedCoherence

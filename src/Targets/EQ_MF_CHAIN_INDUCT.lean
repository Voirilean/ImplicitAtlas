import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugLambdaInduct.Step
import ImplicitAtlas.Impl.Full.EQ.MFChainInduct.Main

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.SystemLift ImplicitAtlas.Full.FA.Resolution
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugLambdaInduct
open scoped Classical

theorem verify_EQ_MF_CHAIN_INDUCT
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} {Atl : EquivariantCornerAtlas F}
    (ω : CornerAtlas.EquivariantCoherentOrientation F Atl) {R : Type} [CommRing R]
    (relF bdF : FModule (SuperComplex R) P) (bdArrow : bdF ⟶ relF)
    (relA : ∀ (g : H) (t : FlowTriple P), relF.obj t ⟶ relF.obj (F.gen.triple g t))
    (hsupp : ∀ t, relF.Supp t → F.X.Supp t)
    (hone : (∀ t, HEq (relA 1 t) (𝟙 (relF.obj t))))
    (hmul : (∀ g h t, HEq (relA (g * h) t) (relA h t ≫ relA g (F.gen.triple h t))))
    (hfaceNat : (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
      relF.toFModuleData.faceMap d ≫ relA g T = relA g U ≫ relF.toFModuleData.faceMap d'))
    (hprodNat : (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
      relF.toFModuleData.prodMap d ≫ relA g T =
        (relA g U ⊗ relA g V) ≫ relF.toFModuleData.prodMap d'))
    (val : ∀ (t : FlowTriple P) (h : F.X.Supp t),
      (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R))
    (hact : ∀ (g : H) (r : FlowTriple P) (hr : F.X.Supp r) (h : F.X.Supp (F.gen.triple g r)),
      ∃ bdA : bdF.obj r ⟶ bdF.obj (F.gen.triple g r),
        bdA ≫ bdArrow.app (F.gen.triple g r) = bdArrow.app r ≫ relA g r ∧
        ∀ (x : (relF.obj r).X (FreeResolution.cochainDegree r))
          (μ : (bdF.obj r).X (FreeResolution.cochainDegree r + 1)),
          IsClass (bdArrow.app r) (FreeResolution.cochainDegree r) (val r hr)
            (GA.oneSection (ω.O r (FModule.Strata.top F.X r hr)) R (ω.ω r hr)
              (ω.ω_section r hr)) x μ →
          ∀ (x' : (relF.obj (F.gen.triple g r)).X
                (FreeResolution.cochainDegree (F.gen.triple g r)))
            (μ' : (bdF.obj (F.gen.triple g r)).X
                (FreeResolution.cochainDegree (F.gen.triple g r) + 1)),
            HEq x' (((relA g r).f (FreeResolution.cochainDegree r)).hom x) →
            HEq μ' ((bdA.f (FreeResolution.cochainDegree r + 1)).hom μ) →
            IsClass (bdArrow.app (F.gen.triple g r))
              (FreeResolution.cochainDegree (F.gen.triple g r)) (val (F.gen.triple g r) h)
              (GA.oneSection (ω.O (F.gen.triple g r)
                  (FModule.Strata.top F.X (F.gen.triple g r) h)) R (ω.ω (F.gen.triple g r) h)
                (ω.ω_section (F.gen.triple g r) h)) x' μ')
    (hstep : (∀ (t : FlowTriple P) (h : F.X.Supp t)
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
            (((t).vdim.negOnePow : ℤˣ) : ℤ) • GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h) (ω.ω_section t h)))) :
    ∃ (c : Resolution.ChainSystemData relF FreeResolution.cochainDegree)
      (mu : ∀ t, (bdF.obj t).X (FreeResolution.cochainDegree t + 1)),
      (∀ g t, HEq (((relA g t).f (FreeResolution.cochainDegree t)).hom (c.chain t))
        (c.chain (F.gen.triple g t))) ∧
      (∀ t, ((bdF.obj t).d (FreeResolution.cochainDegree t + 1)
        (FreeResolution.cochainDegree t + 1 + 1)).hom (mu t) = 0) ∧
      (∀ t, ((relF.obj t).d (FreeResolution.cochainDegree t)
          (FreeResolution.cochainDegree t + 1)).hom (c.chain t) =
        ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom (mu t)) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t),
        IsClass (bdArrow.app t) (FreeResolution.cochainDegree t) (val t h)
          (((t.vdim.negOnePow : ℤˣ) : ℤ) •
            GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h) (ω.ω_section t h))
          (c.chain t) (mu t)) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t), (∀ x, ω.ω t h x = 0) → c.chain t = 0) :=
  ImplicitAtlas.Full.EQ.MFChainInduct.chain_induct ω relF bdF bdArrow relA hsupp hone hmul
    hfaceNat hprodNat val hact hstep

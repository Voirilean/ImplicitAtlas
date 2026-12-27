import ImplicitAtlas.Impl.Full.FA.SystemLift.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_SYSTEM_LIFT :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (ρ : GeneratorAction Z P H) {R : Type} [CommRing R] (Q W : FModule (SuperComplex R) P) (π : FModule.Hom Q W),
      (∀ t i, Function.Surjective (lmap ((π.app t).f i))) →
      (∀ t i, IsIso ((Hf R i).map (π.app t))) →
      (∀ t, Finite (FModule.Strata Q t)) →
      ∀ (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
        (actQ : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (ρ.triple g t))
        (actW : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t)),
        (∀ t, HEq (actQ 1 t) (𝟙 (Q.obj t))) →
        (∀ g h t, HEq (actQ (g * h) t) (actQ h t ≫ actQ g (ρ.triple h t))) →
        (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
          (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
          Q.toFModuleData.faceMap d ≫ actQ g T = actQ g U ≫ Q.toFModuleData.faceMap d') →
        (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
          (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
          d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
          Q.toFModuleData.prodMap d ≫ actQ g T =
            (actQ g U ⊗ actQ g V) ≫ Q.toFModuleData.prodMap d') →
        (∀ g t, π.app t ≫ actW g t = actQ g t ≫ π.app (ρ.triple g t)) →
        (∀ g t, HEq (((actW g t).f (FreeResolution.cochainDegree t)).hom (c.chain t))
          (c.chain (ρ.triple g t))) →
        ((∀ g : H, Even (ρ.gr g)) ∨
          ((∀ (T A B : FlowTriple P), ProdDatum T A B → c.chain A = 0 ∨ c.chain B = 0) ∧
            (∀ (T X : FlowTriple P), FaceDatum T X → c.chain X = 0))) →
        ∃ c' : Resolution.ChainSystemData Q FreeResolution.cochainDegree,
          (∀ t, ((π.app t).f (FreeResolution.cochainDegree t)).hom (c'.chain t) = c.chain t) ∧
          (∀ g t, HEq (((actQ g t).f (FreeResolution.cochainDegree t)).hom (c'.chain t))
            (c'.chain (ρ.triple g t))) :=
  @ImplicitAtlas.Full.FA.SystemLift.exists_lift

end

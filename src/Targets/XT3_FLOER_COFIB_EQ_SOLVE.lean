import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Solve.Main

noncomputable section
open ImplicitAtlas.Full.FA
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem verify_XT3_FLOER_COFIB_EQ_SOLVE :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (ρ : GeneratorAction Z P H) {R : Type} [CommRing R] (W : FModule (SuperComplex R) P),
      (∀ t, Cofibrant R (W.obj t)) → (∀ t, Finite (FModule.Strata W t)) →
      ∀ (act : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t)),
        (∀ t, HEq (act 1 t) (𝟙 (W.obj t))) →
        (∀ g h t, HEq (act (g * h) t) (act h t ≫ act g (ρ.triple h t))) →
        (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
          (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
          W.toFModuleData.faceMap d ≫ act g T = act g U ≫ W.toFModuleData.faceMap d') →
        (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
          (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
          d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
          W.toFModuleData.prodMap d ≫ act g T =
            (act g U ⊗ act g V) ≫ W.toFModuleData.prodMap d') →
        ∃ (Q : FModule (SuperComplex R) P) (π : Q ⟶ W)
          (act' : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (ρ.triple g t)),
          FModule.ReplacementEquations W Q π ∧
          (∀ t, HEq (act' 1 t) (𝟙 (Q.obj t))) ∧
          (∀ g h t, HEq (act' (g * h) t) (act' h t ≫ act' g (ρ.triple h t))) ∧
          (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
            (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
            Q.toFModuleData.faceMap d ≫ act' g T = act' g U ≫ Q.toFModuleData.faceMap d') ∧
          (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
            (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
            d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
            Q.toFModuleData.prodMap d ≫ act' g T =
              (act' g U ⊗ act' g V) ≫ Q.toFModuleData.prodMap d') ∧
          (∀ g t, π.app t ≫ act g t = act' g t ≫ π.app (ρ.triple g t)) :=
  @ImplicitAtlas.Full.FA.CofibrantExists.exists_equivariant_solution

end

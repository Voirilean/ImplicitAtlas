# XT3_FLOER_COFIB_EQ 父卡装配（已用子卡陈述作假设编译通过，job 4c803b7a）

拆卡：_ORDER（factorPrec 良基）、_SOLVE（H-等变递归解）、_PROPS（性质与边界余极限投射）。
父卡只需在 Impl/Full/FA/CofibrantExists/Main.lean 里把下面的 hsolve/hprops 换成子卡定理 exists_equivariant_solution / replacement_properties，并把定理改名为 exists_equivariant。

```lean
import ImplicitAtlas.Impl.Full.FA.CofibrantFlow.Replacement
import ImplicitAtlas.Specs.Full.FA.FlowCategory

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-- Assembly check: the three child statements give the parent target. -/
theorem assembly_check
    (hsolve : ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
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
          (∀ g t, π.app t ≫ act g t = act' g t ≫ π.app (ρ.triple g t)))
    (hprops : ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]
      (W Q : FModule (SuperComplex R) P) (π : Q ⟶ W),
      W.ReplacementInput → FModule.ReplacementEquations W Q π →
      FModule.ReplacementProperties W Q π ∧
        ∀ (u : FlowTriple P) (hu : W.Supp u)
          [HasColimit (FModule.replacementBoundary W Q u hu)],
          Cofibrant R (colimit (FModule.replacementBoundary W Q u hu))) :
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
        ∃ (r : FModule.CofibrantReplacement W)
          (act' : ∀ (g : H) (t : FlowTriple P), r.Q.obj t ⟶ r.Q.obj (ρ.triple g t)),
          (∀ t, HEq (act' 1 t) (𝟙 (r.Q.obj t))) ∧
          (∀ g h t, HEq (act' (g * h) t) (act' h t ≫ act' g (ρ.triple h t))) ∧
          (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
            (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
            r.Q.toFModuleData.faceMap d ≫ act' g T = act' g U ≫ r.Q.toFModuleData.faceMap d') ∧
          (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
            (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
            d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
            r.Q.toFModuleData.prodMap d ≫ act' g T =
              (act' g U ⊗ act' g V) ≫ r.Q.toFModuleData.prodMap d') ∧
          (∀ g t, r.π.app t ≫ act g t = act' g t ≫ r.π.app (ρ.triple g t)) := by
  intro Z P H _ ρ R _ W hc hf act h1 h2 h3 h4
  obtain ⟨Q, π, act', heq, a1, a2, a3, a4, a5⟩ := hsolve ρ W hc hf act h1 h2 h3 h4
  obtain ⟨⟨hQ, hsupp, hsurj, hqis⟩, hK⟩ := hprops W Q π ⟨hc, hf⟩ heq
  have cyl : ∀ t : FlowTriple P, ∃ K : SuperComplex R, Cofibrant R K ∧
      ∃ (g : K ⟶ W.obj t) (e : Q.obj t ≅ mappingCylinder g), e.hom ≫ cylProj g = π.app t := by
    intro t
    by_cases ht : W.Supp t
    · obtain ⟨hc1, hc2, v, _, e, he, _⟩ := heq.2 t ht
      exact ⟨_, hK t ht, _, e, he⟩
    · have hW0 : IsInitialObj (W.obj t) := by
        by_contra h
        exact ht (FModule.Supp.nonzero t h)
      have hW : IsZero (W.obj t) := by
        obtain ⟨i⟩ := hW0
        exact (isZero_zero (SuperComplex R)).of_iso
          (i.uniqueUpToIso (isZero_zero (SuperComplex R)).isInitial)
      have hQ0 : IsZero (Q.obj t) := heq.1 t ht
      have hz : ∀ (j : ℤ) (x : (W.obj t).X j), x = 0 := by
        intro j x
        have h0 : IsZero ((W.obj t).X j) :=
          (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) j).map_isZero hW
        have := congrArg (fun f => ModuleCat.Hom.hom f x) ((IsZero.iff_id_eq_zero _).mp h0)
        simpa using this
      have hcyl : IsZero (mappingCylinder (𝟙 (W.obj t))) := by
        rw [IsZero.iff_id_eq_zero]
        refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        show x = (0 : cylTerm (W.obj t) (W.obj t) i)
        exact Prod.ext (hz _ _) (Prod.ext (hz _ _) (hz _ _))
      exact ⟨W.obj t, hc t, 𝟙 _, hQ0.iso hcyl, hQ0.eq_of_src _ _⟩
  exact ⟨⟨Q, hQ, π, hsurj, hqis, hsupp, cyl⟩, act', a1, a2, a3, a4, a5⟩

end ImplicitAtlas.Full.FA.CofibrantExists
end
```

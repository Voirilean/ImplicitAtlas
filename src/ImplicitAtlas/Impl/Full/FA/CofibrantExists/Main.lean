import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Solve.Main
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Main
import ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.Main

/-! # Pardon Def. 7.4.5: the equivariant cofibrant replacement -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace ImplicitAtlas.Full.FA.CofibrantExists

theorem exists_equivariant {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    (ρ : GeneratorAction Z P H) {R : Type} [CommRing R] (W : FModule (SuperComplex R) P)
    (hcof : ∀ t, Cofibrant R (W.obj t)) (hfin : ∀ t, Finite (FModule.Strata W t))
    (act : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t))
    (h1 : ∀ t, HEq (act 1 t) (𝟙 (W.obj t)))
    (h2 : ∀ g h t, HEq (act (g * h) t) (act h t ≫ act g (ρ.triple h t)))
    (h3 : ∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
      W.toFModuleData.faceMap d ≫ act g T = act g U ≫ W.toFModuleData.faceMap d')
    (h4 : ∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
      W.toFModuleData.prodMap d ≫ act g T = (act g U ⊗ act g V) ≫ W.toFModuleData.prodMap d') :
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
  obtain ⟨Q, π, act', he, a1, a2, a3, a4, a5⟩ :=
    exists_equivariant_solution ρ W hcof hfin act h1 h2 h3 h4
  obtain ⟨⟨qc, qs, qsurj, qqis⟩, qK⟩ := replacement_properties W Q π ⟨hcof, hfin⟩ he
  have hcyl : ∀ t : FlowTriple P, ∃ K : SuperComplex R, Cofibrant R K ∧
      ∃ (g : K ⟶ W.obj t) (e : Q.obj t ≅ mappingCylinder g), e.hom ≫ cylProj g = π.app t := by
    intro t
    by_cases ht : W.Supp t
    · obtain ⟨hcQ, hcW, v, -, e, hep, -⟩ := he.2 t ht
      exact ⟨_, qK t ht, FModule.replacementDiagonal W Q t ht v, e, hep⟩
    · have hQ : IsZero (Q.obj t) := he.1 t ht
      have hW : IsZero (W.obj t) := by
        have hi : IsInitialObj (W.obj t) := by
          by_contra h
          exact ht (FModule.Supp.nonzero t h)
        rw [SuperComplex.isInitialObj_iff] at hi
        refine (SuperComplex.isZero_iff_forall R _).2 fun n => ?_
        haveI := hi n
        exact ModuleCat.isZero_of_subsingleton _
      have hc : IsZero (mappingCylinder (0 : Q.obj t ⟶ W.obj t)) :=
        ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.isZero_mappingCylinder _ hQ hW
      exact ⟨Q.obj t, qc.obj t, 0, hQ.iso hc, hQ.eq_of_src _ _⟩
  exact ⟨⟨Q, qc, π, qsurj, qqis, qs, hcyl⟩, act', a1, a2, a3, a4, a5⟩

end ImplicitAtlas.Full.FA.CofibrantExists

end

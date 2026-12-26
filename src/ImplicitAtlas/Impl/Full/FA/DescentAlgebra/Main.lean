import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Loop
import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Invariance

/-!
# XT3_FLOER_DESCENT: descent and invariance of the Floer diagrams (Pardon §7.7–7.8)

* `lemma775`: Lemma 7.7.5, descent along a trivial Kan fibration.
* `flowDescent`: Definition 7.7.6, the descended diagram of the resolution.
* `lemma781`, `lemma782`, `lemma783`: invariance under subatlases, shrinking of charts and
  change of the coefficient ring.
* `descent_and_invariance`: the conjunction of the five statements.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.DescentAlgebra

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.DgModule

theorem lemma775 (X : SimpBase.{0}) (Ztilde : SemiBase.{0}) (π : SemiMap Ztilde X.toSemiBase)
    (S : Type) [Ring S] (G : GradedRingStr S) (Ht : DgNerveDiagram.{0, 0, 0} Ztilde S G) :
    Lemma775Statement X Ztilde π Ht := by
  intro hlift _ hloop
  have hloop' : ∀ (k : Ztilde.cell 1) (w : Ztilde.cell 0) (p : Ztilde.vertex k = w)
      (q : Ztilde.lastVertex k = w), (∃ v, π.app 1 k = degLoop X v) →
      ChainHomotopic (edgeBetween Ht.toH0Diagram.obj Ht.toH0Diagram.edge k p q)
        (ChainMap.id (Ht.toH0Diagram.obj w)) := by
    rintro k w p q ⟨v, hv⟩
    have h : Ztilde.vertex k = Ztilde.lastVertex k := p.trans q.symm
    exact (loop_iff Ht.toH0Diagram.obj Ht.toH0Diagram.edge k h p q).mpr
      (hloop k h (hv ▸ isDegenerate_degLoop X v))
  refine ⟨?_, fun H₁ H₂ c₁ c₂ => ?_⟩
  · obtain ⟨H, ⟨c⟩⟩ := exists_descent hlift hloop'
    exact ⟨H, ⟨toDescent c⟩⟩
  · exact exists_unique_iso hlift (degTrivial_of_comparison hlift hloop' (ofDescent c₁))
      (degTrivial_of_comparison hlift hloop' (ofDescent c₂)) (ofDescent c₁) (ofDescent c₂)

theorem flowDescent (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
    (S : Type) [Ring S] (G : GradedRingStr S)
    (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
    (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
      (Htilde.obj v).carrier ≃ novikovSubmodule R
        (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
    (reg : ∀ (v : X.cell 0) (p : P.gen v),
      Set (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
    (orient : ∀ (v : X.cell 0) (p : P.gen v),
      degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R) :
    FlowDescentStatement E A ω R Γ F π S G Htilde carrierEquiv reg orient := by
  intro _ hπ hres hdeg hunit hlift _
  have hloop : ∀ (k : (resolutionSemiBase F).cell 1) (w : (resolutionSemiBase F).cell 0)
      (p : (resolutionSemiBase F).vertex k = w) (q : (resolutionSemiBase F).lastVertex k = w),
      (∃ v, π.app 1 k = degLoop X v) →
      ChainHomotopic (edgeBetween Htilde.toH0Diagram.obj Htilde.toH0Diagram.edge k p q)
        (ChainMap.id (Htilde.toH0Diagram.obj w)) :=
    fun k w p q hk => resolution_loop F π hπ Htilde carrierEquiv hres (fun v => (hdeg v).2) hunit
      hlift k w p q hk
  refine ⟨?_, fun H₁ H₂ c₁ c₂ => ?_, fun Hdiag c => ?_⟩
  · obtain ⟨Hd, ⟨c⟩⟩ := exists_descent hlift hloop
    exact ⟨Hd, ⟨toDescent c⟩⟩
  · exact exists_unique_iso hlift (degTrivial_of_comparison hlift hloop (ofDescent c₁))
      (degTrivial_of_comparison hlift hloop (ofDescent c₂)) (ofDescent c₁) (ofDescent c₂)
  · exact degenerateEdgesTrivial_of_degTrivial
      (degTrivial_of_comparison hlift hloop (ofDescent c))

theorem lemma781 :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (B A : EquivariantCornerAtlas E) (sub : EquivariantSubatlas B A)
      (ωB : CornerAtlas.EquivariantCoherentOrientation E B)
      (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (hω : SubatlasOrientationCompat sub ωB ω)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (FB : ResolutionFaceData E B ωB R) (F : ResolutionFaceData E A ω R)
      (πB : SemiMap (resolutionSemiBase FB) X.toSemiBase)
      (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
      (ι : SemiMap (resolutionSemiBase FB) (resolutionSemiBase F))
      (S : Type) [Ring S] (G : GradedRingStr S)
      (HtildeB : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase FB) S G)
      (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
      (HB Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
      (cB : DescentComparison πB HtildeB HB) (cDesc : DescentComparison π Htilde Hdiag)
      (reg : ∀ (v : X.cell 0) (p : P.gen v),
        Set (degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
      (orient : ∀ (v : X.cell 0) (p : P.gen v),
        degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
      Lemma781Statement E B A sub ωB ω hω R Γ FB F πB π ι S G HtildeB Htilde HB Hdiag
        cB cDesc reg orient := by
  intro X P H _ E B A sub ωB ω hω R _ Γ FB F πB π ι S _ G HtildeB Htilde HB Hdiag cB cDesc
    reg orient
  intro _ _ hHB hHA hliftB _ _ _ hπ compat
  exact invariance ι hπ hliftB cB cDesc hHB hHA compat

theorem lemma782 :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A' A : EquivariantCornerAtlas E) (shr : EquivariantAtlasShrinking A' A)
      (ω' : CornerAtlas.EquivariantCoherentOrientation E A')
      (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (hω' : ShrinkingOrientationCompat shr ω' ω)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (F' : ResolutionFaceData E A' ω' R) (F : ResolutionFaceData E A ω R)
      (π' : SemiMap (resolutionSemiBase F') X.toSemiBase)
      (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
      (sMap : SemiMap (resolutionSemiBase F') (resolutionSemiBase F))
      (S : Type) [Ring S] (G : GradedRingStr S)
      (Htilde' : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F') S G)
      (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
      (H' Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
      (c' : DescentComparison π' Htilde' H') (cDesc : DescentComparison π Htilde Hdiag)
      (reg : ∀ (v : X.cell 0) (p : P.gen v),
        Set (degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
      (orient : ∀ (v : X.cell 0) (p : P.gen v),
        degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
      Lemma782Statement E A' A shr ω' ω hω' R Γ F' F π' π sMap S G Htilde' Htilde H' Hdiag
        c' cDesc reg orient := by
  intro X P H _ E A' A shr ω' ω hω' R _ Γ F' F π' π sMap S _ G Htilde' Htilde H' Hdiag c'
    cDesc reg orient
  intro _ _ hH' hHA hlift' _ _ _ hπ compat
  exact invariance sMap hπ hlift' c' cDesc hH' hHA compat

theorem lemma783 :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (R' : Type) [CommRing R'] (φ : R →+* R') (Γ : GradedActionGroup H)
      (F : ResolutionFaceData E A ω R) (FR' : ResolutionFaceData E A ω R')
      (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
      (πR' : SemiMap (resolutionSemiBase FR') X.toSemiBase)
      (bMap : SemiMap (resolutionSemiBase F) (resolutionSemiBase FR'))
      (SR : Type) [Ring SR] (GR : GradedRingStr SR)
      (SR' : Type) [Ring SR'] (GR' : GradedRingStr SR')
      (Φ : SR →+* SR')
      (HtildeR : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) SR GR)
      (HtildeR_bc : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) SR' GR')
      (HtildeR' : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase FR') SR' GR')
      (HR : H0Diagram.{0, 0, 0} X.toSemiBase SR GR)
      (HR' HR_bc : H0Diagram.{0, 0, 0} X.toSemiBase SR' GR')
      (bcData : BaseChangeDiagramData Φ HR HR_bc)
      (cR' : DescentComparison πR' HtildeR' HR')
      (cBC : DescentComparison π HtildeR_bc HR_bc)
      (reg : ∀ (v : X.cell 0) (p : P.gen v),
        Set (degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
      (orient : ∀ (v : X.cell 0) (p : P.gen v),
        degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
      Lemma783Statement E A ω R R' φ Γ F FR' π πR' bMap SR GR SR' GR' Φ HtildeR
        HtildeR_bc HtildeR' HR HR' HR_bc bcData cR' cBC reg orient := by
  intro X P H _ E A ω R _ R' _ φ Γ F FR' π πR' bMap SR _ GR SR' _ GR' Φ HtildeR HtildeR_bc
    HtildeR' HR HR' HR_bc bcData cR' cBC reg orient
  intro _ _ _ hHR' hHbc hliftR _ _ _ hπ _ compat
  exact invariance bMap hπ hliftR cBC cR' hHbc hHR' compat

theorem descent_and_invariance :
    (∀ (X : SimpBase.{0}) (Ztilde : SemiBase.{0}) (π : SemiMap Ztilde X.toSemiBase)
        (S : Type) [Ring S] (G : GradedRingStr S) (Ht : DgNerveDiagram.{0, 0, 0} Ztilde S G),
        Lemma775Statement X Ztilde π Ht) ∧
    (∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
      (S : Type) [Ring S] (G : GradedRingStr S)
      (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
      (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
        (Htilde.obj v).carrier ≃ novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (topStdSimplex 0))) (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
      (reg : ∀ (v : X.cell 0) (p : P.gen v),
        Set (degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
      (orient : ∀ (v : X.cell 0) (p : P.gen v),
        degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
      FlowDescentStatement E A ω R Γ F π S G Htilde carrierEquiv reg orient) ∧
    (∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (B A : EquivariantCornerAtlas E) (sub : EquivariantSubatlas B A)
      (ωB : CornerAtlas.EquivariantCoherentOrientation E B)
      (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (hω : SubatlasOrientationCompat sub ωB ω)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (FB : ResolutionFaceData E B ωB R) (F : ResolutionFaceData E A ω R)
      (πB : SemiMap (resolutionSemiBase FB) X.toSemiBase)
      (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
      (ι : SemiMap (resolutionSemiBase FB) (resolutionSemiBase F))
      (S : Type) [Ring S] (G : GradedRingStr S)
      (HtildeB : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase FB) S G)
      (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
      (HB Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
      (cB : DescentComparison πB HtildeB HB) (cDesc : DescentComparison π Htilde Hdiag)
      (reg : ∀ (v : X.cell 0) (p : P.gen v),
        Set (degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
      (orient : ∀ (v : X.cell 0) (p : P.gen v),
        degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
      Lemma781Statement E B A sub ωB ω hω R Γ FB F πB π ι S G HtildeB Htilde HB Hdiag
        cB cDesc reg orient) ∧
    (∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A' A : EquivariantCornerAtlas E) (shr : EquivariantAtlasShrinking A' A)
      (ω' : CornerAtlas.EquivariantCoherentOrientation E A')
      (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (hω' : ShrinkingOrientationCompat shr ω' ω)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (F' : ResolutionFaceData E A' ω' R) (F : ResolutionFaceData E A ω R)
      (π' : SemiMap (resolutionSemiBase F') X.toSemiBase)
      (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
      (sMap : SemiMap (resolutionSemiBase F') (resolutionSemiBase F))
      (S : Type) [Ring S] (G : GradedRingStr S)
      (Htilde' : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F') S G)
      (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
      (H' Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
      (c' : DescentComparison π' Htilde' H') (cDesc : DescentComparison π Htilde Hdiag)
      (reg : ∀ (v : X.cell 0) (p : P.gen v),
        Set (degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
      (orient : ∀ (v : X.cell 0) (p : P.gen v),
        degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
      Lemma782Statement E A' A shr ω' ω hω' R Γ F' F π' π sMap S G Htilde' Htilde H' Hdiag
        c' cDesc reg orient) ∧
    (∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (R' : Type) [CommRing R'] (φ : R →+* R') (Γ : GradedActionGroup H)
      (F : ResolutionFaceData E A ω R) (FR' : ResolutionFaceData E A ω R')
      (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
      (πR' : SemiMap (resolutionSemiBase FR') X.toSemiBase)
      (bMap : SemiMap (resolutionSemiBase F) (resolutionSemiBase FR'))
      (SR : Type) [Ring SR] (GR : GradedRingStr SR)
      (SR' : Type) [Ring SR'] (GR' : GradedRingStr SR')
      (Φ : SR →+* SR')
      (HtildeR : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) SR GR)
      (HtildeR_bc : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) SR' GR')
      (HtildeR' : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase FR') SR' GR')
      (HR : H0Diagram.{0, 0, 0} X.toSemiBase SR GR)
      (HR' HR_bc : H0Diagram.{0, 0, 0} X.toSemiBase SR' GR')
      (bcData : BaseChangeDiagramData Φ HR HR_bc)
      (cR' : DescentComparison πR' HtildeR' HR')
      (cBC : DescentComparison π HtildeR_bc HR_bc)
      (reg : ∀ (v : X.cell 0) (p : P.gen v),
        Set (degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
      (orient : ∀ (v : X.cell 0) (p : P.gen v),
        degenerateFlowSpace E (degenerateSimplex X v)
          (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
      Lemma783Statement E A ω R R' φ Γ F FR' π πR' bMap SR GR SR' GR' Φ HtildeR
        HtildeR_bc HtildeR' HR HR' HR_bc bcData cR' cBC reg orient) :=
  ⟨lemma775, flowDescent, lemma781, lemma782, lemma783⟩

end ImplicitAtlas.Full.FA.DescentAlgebra
end

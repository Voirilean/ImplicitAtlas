import ImplicitAtlas.Specs.Full.FA.FlowDescent

noncomputable section
namespace ImplicitAtlas.Full.FA

def FloerTheory' : Prop :=
  ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H),
    (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
    Nonempty (X.cell 0) →
    (∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) →
    (∀ (n : ℕ) (σ : X.cell n), ∃ ρ : ResolutionData E A ω R n,
      ρ.toSemiMap.app n (topStdSimplex n) = σ) ∧
    (∃ F : ResolutionFaceData E A ω R, ∃ π : SemiMap (resolutionSemiBase F) X.toSemiBase,
      (∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n),
        π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) ∧
      boundaryLifting π ∧ hornLifting π ∧
      (∀ (S : Type) [Ring S] (G : GradedRingStr S),
        (∀ (obj : (resolutionSemiBase F).cell 0 → GradedModule.{0, 0} S G)
            (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
              (obj v).carrier ≃ novikovSubmodule R (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
                (P.action (v.toSemiMap.app 0 (topStdSimplex 0)))),
            TwistedResolutionMapStatement E A ω R Γ hΓ F S G obj carrierEquiv) ∧
        (∀ (Ztilde : SemiBase) (πt : SemiMap Ztilde X.toSemiBase)
            (Ht : DgNerveDiagram.{0, 0, 0} Ztilde S G),
          Lemma775Statement X Ztilde πt Ht) ∧
        (∀ (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
        (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
          (Htilde.obj v).carrier ≃ novikovSubmodule R
            (P.grade (v.toSemiMap.app 0 (topStdSimplex 0))) (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
            (reg : ∀ (v : X.cell 0) (p : P.gen v),
              Set (degenerateFlowSpace E (degenerateSimplex X v)
                (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
            (orient : ∀ (v : X.cell 0) (p : P.gen v),
              degenerateFlowSpace E (degenerateSimplex X v)
                (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
            (∀ v : X.cell 0,
              degenerateFlowConditions
                (degenerateFlowSpace E (degenerateSimplex X v)
                  (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v))
                (reg v) (orient v)) →
            FlowDescentStatement E A ω R Γ F π S G Htilde carrierEquiv reg orient ∧
            (∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
                (cDesc : DescentComparison π Htilde Hdiag),
              (∀ (B : EquivariantCornerAtlas E) (sub : EquivariantSubatlas B A)
                  (ωB : CornerAtlas.EquivariantCoherentOrientation E B)
                  (hω : SubatlasOrientationCompat sub ωB ω)
                  (FB : ResolutionFaceData E B ωB R)
                  (πB : SemiMap (resolutionSemiBase FB) X.toSemiBase)
                  (ι : SemiMap (resolutionSemiBase FB) (resolutionSemiBase F))
                  (HtildeB : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase FB) S G)
                  (HB : H0Diagram.{0, 0, 0} X.toSemiBase S G)
                  (cB : DescentComparison πB HtildeB HB),
                  Lemma781Statement E B A sub ωB ω hω R Γ FB F πB π ι S G HtildeB Htilde HB Hdiag
                    cB cDesc reg orient) ∧
              (∀ (A' : EquivariantCornerAtlas E) (shr : EquivariantAtlasShrinking A' A)
                  (ω' : CornerAtlas.EquivariantCoherentOrientation E A')
                  (hω' : ShrinkingOrientationCompat shr ω' ω)
                  (F' : ResolutionFaceData E A' ω' R)
                  (π' : SemiMap (resolutionSemiBase F') X.toSemiBase)
                  (sMap : SemiMap (resolutionSemiBase F') (resolutionSemiBase F))
                  (Htilde' : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F') S G)
                  (H' : H0Diagram.{0, 0, 0} X.toSemiBase S G)
                  (c' : DescentComparison π' Htilde' H'),
                  Lemma782Statement E A' A shr ω' ω hω' R Γ F' F π' π sMap S G Htilde' Htilde H' Hdiag
                    c' cDesc reg orient) ∧
              (∀ (R' : Type) [CommRing R'] (φ : R →+* R')
                  (FR' : ResolutionFaceData E A ω R')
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
                  (cBC : DescentComparison π HtildeR_bc HR_bc),
                  Lemma783Statement E A ω R R' φ Γ F FR' π πR' bMap SR GR SR' GR' Φ HtildeR
                    HtildeR_bc HtildeR' HR HR' HR_bc bcData cR' cBC reg orient)) ∧
            (∀ (hfin : ZeroVirtualDimensionFinite E),
              IsEverywhereRegular A.toCornerAtlas →
              ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
                  (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
                  ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
                MatrixCoefficientStatement E A ω orientEval hfin R ∧
                (∀ (obj : X.cell 0 → GradedModule.{0, 0} S G)
                    (carrierEquiv : ∀ v : X.cell 0,
                      (obj v).carrier ≃ novikovSubmodule R (P.grade v) (P.action v)),
                    CountingDiagramStatement E A ω orientEval hfin R Γ S G obj carrierEquiv) ∧
                (∃ Hprime : DgNerveDiagram.{0, 0, 0} X.toSemiBase S G,
                  ∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
                    (cDesc : DescentComparison π Htilde Hdiag),
                    RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
                      Hprime reg orient) ∧
                (IsResolutionDiagram Htilde carrierEquiv →
                  ∃ Hprime : DgNerveDiagram.{0, 0, 0} X.toSemiBase S G,
                  ∃ e : ∀ z : X.cell 0,
                      (Hprime.obj z).carrier ≃ novikovSubmodule R (P.grade z) (P.action z),
                    IsCountingDiagram E ω orientEval hfin R Hprime e ∧
                    ∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
                      (cDesc : DescentComparison π Htilde Hdiag),
                      RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
                        Hprime reg orient)))) ∧
      (DegenerateDiagonalRegular E A ω → DegenerateDiagonalUnit F))

end ImplicitAtlas.Full.FA
end

noncomputable section
namespace ImplicitAtlas.Full.FA

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]

/-- Def. 7.5.3 (FA04–FA06): over every `n`-simplex `σ` of `X` there is resolution data. -/
theorem FloerTheory'.resolutionData (hT : FloerTheory')
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hX : Nonempty (X.cell 0))
    (hR : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) (n : ℕ) (σ : X.cell n) :
    ∃ ρ : ResolutionData E A ω R n, ρ.toSemiMap.app n (topStdSimplex n) = σ :=
  (hT X P H E A ω R Γ hΓ hX hR).1 n σ

/-- Def. 7.5.3 + Prop. 7.5.5 (FA06): the resolution `π : Z̃• → Z•` exists, with face data `F`; it is
the canonical projection, has the right lifting property with respect to the boundary inclusions and
the horn inclusions, and its diagonal coefficients over degenerate edges are `1` when those edges
carry regular diagonal points (Def. 7.7.6 (i)–(ii)). -/
theorem FloerTheory'.trivialKanResolution (hT : FloerTheory')
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hX : Nonempty (X.cell 0))
    (hR : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) :
    ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
      (∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n),
        π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) ∧
      boundaryLifting π ∧ hornLifting π ∧
      (DegenerateDiagonalRegular E A ω → DegenerateDiagonalUnit F) := by
  obtain ⟨F, π, hπ, hb, hh, -, hu⟩ := (hT X P H E A ω R Γ hΓ hX hR).2
  exact ⟨F, π, hπ, hb, hh, hu⟩

/-- Def. 7.7.3, (7.7.3), (7.6.1) (FA08-A `TwistedResolutionMapStatement`): on the resolution, for every
graded `S`-module presentation `obj` of the Novikov modules, the twisted resolution maps satisfy all
the identities of §7.6–7.7 (additivity, `R`- and `R[[H]]`-linearity, degree, boundedness, dg-nerve
relations). -/
theorem FloerTheory'.twistedResolutionMaps (hT : FloerTheory')
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hX : Nonempty (X.cell 0))
    (hR : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) (S : Type) [Ring S]
    (G : GradedRingStr S) :
    ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
      boundaryLifting π ∧ hornLifting π ∧
      ∀ (obj : (resolutionSemiBase F).cell 0 → GradedModule.{0, 0} S G)
        (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
          (obj v).carrier ≃ novikovSubmodule R (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
            (P.action (v.toSemiMap.app 0 (topStdSimplex 0)))),
        TwistedResolutionMapStatement E A ω R Γ hΓ F S G obj carrierEquiv := by
  obtain ⟨F, π, -, hb, hh, hAll, -⟩ := (hT X P H E A ω R Γ hΓ hX hR).2
  exact ⟨F, π, hb, hh, fun obj carrierEquiv => (hAll S G).1 obj carrierEquiv⟩

/-- Lemma 7.7.5 (FA08-A `Lemma775Statement`): the abstract descent criterion holds for every
semisimplicial set over `X` equipped with a dg-nerve diagram. -/
theorem FloerTheory'.lemma775 (hT : FloerTheory')
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hX : Nonempty (X.cell 0))
    (hR : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) (S : Type) [Ring S]
    (G : GradedRingStr S) :
    ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
      boundaryLifting π ∧ hornLifting π ∧
      ∀ (Ztilde : SemiBase) (πt : SemiMap Ztilde X.toSemiBase)
        (Ht : DgNerveDiagram.{0, 0, 0} Ztilde S G),
        Lemma775Statement X Ztilde πt Ht := by
  obtain ⟨F, π, -, hb, hh, hAll, -⟩ := (hT X P H E A ω R Γ hΓ hX hR).2
  exact ⟨F, π, hb, hh, fun Ztilde πt Ht => (hAll S G).2.1 Ztilde πt Ht⟩

/-- Def. 7.7.6 (FA08-A `FlowDescentStatement`): under the degeneracy conditions `degenerateFlowConditions`
(Def. 7.7.6 (i)–(ii), expressed through the locked definition of this card) every dg-nerve diagram on
the resolution descends to a diagram `H(X)_{A,ω} : X → H⁰(Ch_{R[[H]]})`, uniquely up to unique
isomorphism.  The descent statement additionally takes `DegenerateDiagonalUnit F`, supplied here by
the regularity of the diagonal points (`DegenerateDiagonalRegular`). -/
theorem FloerTheory'.flowDescent (hT : FloerTheory')
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hX : Nonempty (X.cell 0))
    (hR : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) (S : Type) [Ring S]
    (G : GradedRingStr S) :
    ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
      (∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n),
        π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) ∧
      boundaryLifting π ∧ hornLifting π ∧
      (DegenerateDiagonalRegular E A ω → DegenerateDiagonalUnit F) ∧
      ∀ (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
        (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
          (Htilde.obj v).carrier ≃ novikovSubmodule R
            (P.grade (v.toSemiMap.app 0 (topStdSimplex 0))) (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
        (reg : ∀ (v : X.cell 0) (p : P.gen v),
          Set (degenerateFlowSpace E (degenerateSimplex X v)
            (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
        (orient : ∀ (v : X.cell 0) (p : P.gen v),
          degenerateFlowSpace E (degenerateSimplex X v)
            (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
        (∀ v : X.cell 0,
          degenerateFlowConditions
            (degenerateFlowSpace E (degenerateSimplex X v)
              (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v))
            (reg v) (orient v)) →
        FlowDescentStatement E A ω R Γ F π S G Htilde carrierEquiv reg orient := by
  obtain ⟨F, π, hπ, hb, hh, hAll, hu⟩ := (hT X P H E A ω R Γ hΓ hX hR).2
  exact ⟨F, π, hπ, hb, hh, hu, fun Htilde carrierEquiv reg orient hdeg => ((hAll S G).2.2 Htilde carrierEquiv reg orient hdeg).1⟩

/-- Prop. 7.8.4, (7.8.1)–(7.8.2) (FA08-B): when all flow spaces are finite and `X = X^reg`, there is an
evaluation `orientEval` of the orientation local system on the top strata giving the matrix
coefficients (7.8.2), the counting diagram `H'(X)` for every presentation of `R[[P_z]]`, and a
dg-nerve diagram `H'` of `H'(X)` canonically isomorphic to every descent `Hdiag`; over the
resolution diagram, `H'` can be taken to be the counting diagram. -/
theorem FloerTheory'.regularCounting (hT : FloerTheory')
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hX : Nonempty (X.cell 0))
    (hR : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) (S : Type) [Ring S]
    (G : GradedRingStr S) :
    ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
      boundaryLifting π ∧ hornLifting π ∧
      ∀ (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
        (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
          (Htilde.obj v).carrier ≃ novikovSubmodule R
            (P.grade (v.toSemiMap.app 0 (topStdSimplex 0))) (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
        (reg : ∀ (v : X.cell 0) (p : P.gen v),
          Set (degenerateFlowSpace E (degenerateSimplex X v)
            (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
        (orient : ∀ (v : X.cell 0) (p : P.gen v),
          degenerateFlowSpace E (degenerateSimplex X v)
            (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R),
        (∀ v : X.cell 0,
          degenerateFlowConditions
            (degenerateFlowSpace E (degenerateSimplex X v)
              (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v))
            (reg v) (orient v)) →
        ∀ (hfin : ZeroVirtualDimensionFinite E),
          IsEverywhereRegular A.toCornerAtlas →
          ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
              (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
              ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
            MatrixCoefficientStatement E A ω orientEval hfin R ∧
            (∀ (obj : X.cell 0 → GradedModule.{0, 0} S G)
                (carrierEquiv : ∀ v : X.cell 0,
                  (obj v).carrier ≃ novikovSubmodule R (P.grade v) (P.action v)),
                CountingDiagramStatement E A ω orientEval hfin R Γ S G obj carrierEquiv) ∧
            (∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
                (cDesc : DescentComparison π Htilde Hdiag),
              ∃ Hprime : DgNerveDiagram.{0, 0, 0} X.toSemiBase S G,
                RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
                  Hprime reg orient) ∧
            (IsResolutionDiagram Htilde carrierEquiv →
              ∃ Hprime : DgNerveDiagram.{0, 0, 0} X.toSemiBase S G,
              ∃ e : ∀ z : X.cell 0,
                  (Hprime.obj z).carrier ≃ novikovSubmodule R (P.grade z) (P.action z),
                IsCountingDiagram E ω orientEval hfin R Hprime e ∧
                ∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
                  (cDesc : DescentComparison π Htilde Hdiag),
                  RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
                    Hprime reg orient) := by
  obtain ⟨F, π, -, hb, hh, hAll, -⟩ := (hT X P H E A ω R Γ hΓ hX hR).2
  refine ⟨F, π, hb, hh, fun Htilde carrierEquiv reg orient hdeg hfin hreg => ?_⟩
  obtain ⟨orientEval, hm, hc, ⟨Hprime, hR⟩, hcount⟩ :=
    ((hAll S G).2.2 Htilde carrierEquiv reg orient hdeg).2.2 hfin hreg
  exact ⟨orientEval, hm, hc, fun Hdiag cDesc => ⟨Hprime, hR Hdiag cDesc⟩, hcount⟩

end ImplicitAtlas.Full.FA
end

noncomputable section
open ImplicitAtlas.Full.FA

/-- The patched XT3_FLOER_RESOLUTION target is exactly the first conjunct of the patched Prop. -/
example (h : FloerTheory') :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      (∀ t s, ImplicitAtlas.Full.GA.UnitsAt (A.atlas t s).atlas.lab R) →
      ∀ (n : ℕ) (σ : X.cell n), ∃ ρ : ResolutionData E A ω R n,
        ρ.toSemiMap.app n (topStdSimplex n) = σ :=
  fun X P H _ E A ω R _ Γ hΓ hX hR => (h X P H E A ω R Γ hΓ hX hR).1

/-- The patched XT3_FLOER_KAN target is the Kan part of the second conjunct. -/
example (h : FloerTheory') :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
      (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      (R : Type) [CommRing R] (Γ : GradedActionGroup H)
      (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
      Nonempty (X.cell 0) →
      (∀ t s, ImplicitAtlas.Full.GA.UnitsAt (A.atlas t s).atlas.lab R) →
      ∃ F : ResolutionFaceData E A ω R, ∃ π : SemiMap (resolutionSemiBase F) X.toSemiBase,
        (∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n),
          π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) ∧
        boundaryLifting π ∧ hornLifting π :=
  fun X P H _ E A ω R _ Γ hΓ hX hR => by
    obtain ⟨F, π, hπ, hb, hh, -⟩ := (h X P H E A ω R Γ hΓ hX hR).2
    exact ⟨F, π, hπ, hb, hh⟩

end

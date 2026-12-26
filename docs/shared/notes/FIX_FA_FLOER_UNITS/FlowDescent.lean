import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.Resolution
import ImplicitAtlas.Specs.Full.FA.NovikovNerve
import ImplicitAtlas.Specs.Full.FA.DegenerateDescent
import ImplicitAtlas.Specs.Full.FA.RegularCounting

/-!
# Pardon §7.7–7.8: degeneracy conditions on flow spaces and the Floer-theory statement (card FA08)

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.7–7.8
(pp. 68–73): Definition 7.7.6 (i)–(ii), and the conclusions of §7 assembled into one proposition.

* `degenerateFlowConditions` (locked): Def. 7.7.6 (i)–(ii) in abstract form, for a family
  `X i p q` of flow spaces over a fixed vertex (`X i p q = X(σᵢ, p, q)` for the completely degenerate
  `i`-simplex `σᵢ` over that vertex): for every generator `p` the diagonal `X 1 p p` is a single point
  which is regular with orientation `1`, and for `p ≠ q` emptiness of `X 0 p q` propagates to all
  `X i p q`.
* `degenerateFlowConditions_iff`: the abstract form is literally FA08-A's `DegenerateSystemConditions`
  for the degenerate system `degenerateSimplex X v` over a vertex `v`.
* `FloerTheory` (no parameters): the conjunction of the §7 conclusions over the raw inputs of the
  section — an `H`-equivariant flow category diagram `E` over a simplicial base `X` (the Def. 7.2.1
  hypotheses: compact Hausdorff flow spaces, finite strata, `flowFiniteness`, are fields of
  `FlowCategoryDiagram`), an implicit atlas `A`, a coherent orientation `ω`, a commutative ground ring
  `R` and a graded action `Γ` of `H` agreeing with the generator grading/action.  Each conjunct is a
  `*Statement` of the cards FA06 (`ResolutionData`, `resolutionBoundaryLifting`, `boundaryLifting`),
  FA07/FA08-A (`TwistedResolutionMapStatement`, `Lemma775Statement`, `FlowDescentStatement`) and FA08-B
  (`MatrixCoefficientStatement`, `CountingDiagramStatement`, `RegularCountingStatement`,
  `Lemma781Statement`, `Lemma782Statement`, `Lemma783Statement`).  See `notes/FA08.tex` for the
  quantifier-by-quantifier correspondence with the paper.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

/-- Def. 7.7.6 (i)–(ii) (p. 72), abstract form over `X i p q = X(σᵢ, p, q)`, the flow spaces of the
completely degenerate system over a vertex of the simplicial base: (i) for every generator `p`,
`X(σ₁, p, p) = X(σ₁, p, p)^reg` is a single point and `ω(σ₁, p, p) = 1`; (ii) for `p ≠ q`,
`X(σ₀, p, q) = ∅` implies `X(σᵢ, p, q) = ∅` for all `i`. -/
def degenerateFlowConditions {P R : Type} [One R] (X : ℕ → P → P → Type)
    (reg : ∀ p, Set (X 1 p p)) (orient : ∀ p, X 1 p p → R) : Prop :=
  (∀ p, Nonempty (X 1 p p) ∧ Subsingleton (X 1 p p) ∧ reg p = Set.univ ∧ ∀ x, orient p x = 1) ∧
    ∀ p q, p ≠ q → IsEmpty (X 0 p q) → ∀ i, IsEmpty (X i p q)

/-- The abstract degeneracy conditions `degenerateFlowConditions`, instantiated with the flow spaces
`degenerateFlowSpace E d hv hv' i p q = X(d i, p, q)` of a degenerate system `d` over a vertex `v`
(`d i` the completely degenerate `i`-simplex over `v`), are literally FA08-A's
`DegenerateSystemConditions` (DegenerateDescent.lean, Def. 7.7.6 (i)–(ii)). -/
theorem degenerateFlowConditions_iff {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram Z P H) {v : Z.cell 0} (d : ∀ i : ℕ, Z.cell i)
    (hv : ∀ i, Z.vertex (d i) = v) (hv' : ∀ i, Z.lastVertex (d i) = v) (R : Type) [One R]
    (reg : ∀ p : P.gen v, Set (degenerateFlowSpace E d hv hv' 1 p p))
    (orient : ∀ p : P.gen v, degenerateFlowSpace E d hv hv' 1 p p → R) :
    degenerateFlowConditions (degenerateFlowSpace E d hv hv') reg orient ↔
      DegenerateSystemConditions E d hv hv' R reg orient := Iff.rfl

/-- The conclusions of Pardon §7 for Floer-type homology, as one transparent proposition over the raw
inputs of the section (no parameters; universe levels are fixed at `0`, matching the sub-statements
which are stated over `SimpBase.{0}`, `Generators.{0, 0}`, `H : Type`).

For every simplicial base `X`, generator system `P`, group `H`, `H`-equivariant flow category diagram
`E` over `X` (Def. 7.2.1 hypotheses are fields of `E`), equivariant implicit atlas `A`, equivariant
coherent orientation `ω`, commutative ring `R` and graded action `Γ` of `H` whose grading and action
agree with those of the generators of `E`, and provided the simplicial base `X` has at least one
vertex (the paper works with nonempty simplicial sets; over the empty base there is no resolution data
at all, since `ResolutionData` contains a map `Δⁿ → X`):

1. (Def. 7.5.3; FA04–FA06) for every `n` and every `n`-simplex `σ` of `X` there is resolution data
   `ρ` over `σ`.
2. (Def. 7.5.3, Prop. 7.5.5; FA06) there is face data `F` (the semisimplicial resolution
   `Z̃• = resolutionSemiBase F`) and a map `π : Z̃• → X`, sending `ρ` to the simplex of `X` under it,
   which has the right lifting property with respect to the boundary (`boundaryLifting π`) and the
   horns (`hornLifting π`), i.e. a trivial Kan fibration.  Moreover (Def. 7.7.6 (i), Prop. 7.7.4) if
   the diagonal flow spaces over degenerate edges are regular points without new off-diagonal flows
   (`DegenerateDiagonalRegular`), then the diagonal twisted coefficients of loops over them are `1`
   (`DegenerateDiagonalUnit F`).  And for every graded ring `(S, G)`:
   3. (Def. 7.7.3, (7.7.3), (7.6.1); FA08-A) `TwistedResolutionMapStatement`: for every graded
      `S`-module presentation `obj` of the Novikov modules `R[[P_v]]` (`carrierEquiv`; the dg-nerve
      diagram is asserted for `IsNovikovPresentation` with one action `act` of `S` through `R[[H]]`
      for all vertices), the twisted
      resolution maps `f_σ(p) = Σ_q ([[E]]_{σ,p,q} ⊗ id)(λ̃_{σ,p,q}) · q` preserve the Novikov
      modules, are additive, `R`- and `R[[H]]`-linear, of degree `1 - dim σ`, action-bounded and
      satisfy the dg-nerve relations (7.6.1) — all higher identities.
   4. (Lemma 7.7.5; FA08-A) `Lemma775Statement` for every semisimplicial set `Z̃` over `X` and every
      dg-nerve diagram on it: a diagram on a trivial Kan fibration whose endpoint-coinciding edges over
      degenerate edges act as identities descends uniquely up to unique isomorphism.
   5. (Def. 7.7.6; Prop. 7.7.4, Lemma 7.7.5, Prop. 7.5.5; FA08-A) `FlowDescentStatement`: for every
      dg-nerve diagram `H̃` on `Z̃•` and all `reg`/`orient` data on the degenerate systems over the
      vertices of `X`, if `degenerateFlowConditions` holds at every vertex (Def. 7.7.6 (i)–(ii)), then
      `H̃` descends to a diagram `H(X)_{A,ω} : X → H⁰(Ch_{R[[H]]})`, uniquely up to unique isomorphism
      and sending degenerate edges to identities (given `DegenerateDiagonalUnit F`);
      and for every descent `Hdiag` with comparison `cDesc`:
      6. (Lemma 7.8.1, 7.8.2, 7.8.3; FA08-B) `Lemma781Statement` for every equivariant subatlas `B ⊆ A`
         with compatible orientation, `Lemma782Statement` for every shrinking `A'` of `A` with
         compatible orientation, and `Lemma783Statement` for every base change `R → R'` and every ring
         map `S → S'`: canonical isomorphisms of the descended diagrams, unique up to homotopy.
      7. (Prop. 7.8.4, (7.8.1)–(7.8.2); FA08-B) if all zero-virtual-dimensional flow spaces are finite and `X = X^reg`
         (`IsEverywhereRegular`), there is an evaluation `orientEval` of the orientation local system on
         the top strata such that `MatrixCoefficientStatement` (7.8.2) holds, the counting diagram
         `H'(X)` exists (`CountingDiagramStatement`, for every presentation of `R[[P_z]]`), and some
         dg-nerve diagram `H'` is canonically isomorphic to the descent `Hdiag`
         (`RegularCountingStatement`); and if `H̃` is the resolution diagram, such an `H'` can be
         taken to be the counting diagram (`IsCountingDiagram`).

Constructions that the paper carries out (resolution, face data, `π`, the counting diagram, the
evaluation of `ω`) are on the conclusion side; nothing proved in the paper is assumed.

Coefficient ring (Convention 7.0.1): the orders of all covering groups of `A` are invertible in `R`,
`∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R`.  Without this premise there is no resolution data
(`augData.units`). -/
def FloerTheory : Prop :=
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

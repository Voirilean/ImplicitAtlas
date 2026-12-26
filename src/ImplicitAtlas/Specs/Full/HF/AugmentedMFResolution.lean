import Mathlib
import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting
import ImplicitAtlas.Specs.Full.GW.TameGeometry

/-!
# HF08-C2: Pardon §8.7.4 — the augmented MF resolution, its matrix readout, and descent

Reference: Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, arXiv:1309.2370v6: §8.7.4 (p. 90), Proposition 8.7.11 (p. 85),
Remark 8.7.12 (p. 90), and §7.7 (Definition 7.7.3, Definition 7.7.6, Lemma 7.7.5).

Everything below is a *statement* layer: no resolution is constructed and no geometric
existence obligation is discharged.  The geometric input is exactly the EQ08 structure
`EQ.MFAugmentedResolutionCell` (the saturated F-module / S¹-MF F-module choices over each
simplex satisfying the conclusion of Proposition 8.7.11) organised into face data
`EQ.MFResolutionFaceData`; the coefficient readout is exactly `EQ.mfCoefficient` /
`EQ.mfCoefficientAt` ((7.7.3) in the new model) and the carrier condition is exactly
`EQ.IsMFNovikovCarrier` (Definition 7.7.3).  None of these is redefined here.
-/

noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

section MF

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
  {H : Type} [Group H] (E : FA.EquivariantFlowCategoryDiagram Z P H)
  (A : FA.EquivariantCornerAtlas E)
  (orient : FA.CornerAtlas.EquivariantCoherentOrientation E A)
  (Γ : FA.GradedActionGroup H) (G : FA.GradedRingStr (FA.NovikovRing ℚ Γ))

/-- **§8.7.4 (p. 90)**: the new resolution `Z̃• → Z•` of §8.7.4 is the semi-simplicial set of
augmented MF resolution cells (`EQ.MFAugmentedResolutionCell`: the data of F-module
(S¹-)MF-sets over each simplex satisfying the conclusion of Proposition 8.7.11) organised into
face data `F : EQ.MFResolutionFaceData`, and "the rest of the construction of Floer-type
homology groups in §7 applies as written" to it: the augmentation
`π : mfResolutionSemiBase F → Z` is the simplicial projection, is a trivial Kan fibration
(`FA.boundaryLifting`, `FA.hornLifting`), and carries the nerve diagram `Ht` of Definition 7.7.3
over the graded Novikov ring, with Novikov carriers (`e`, `EQ.IsMFNovikovCarrier`) and matrix
coefficients read out of the resolution (`EQ.IsMFResolutionDiagram`).

This is the *existence proposition* of the new model, over `ℚ` and the graded Novikov ring of
`Γ`; the geometric existence of the cells (Proposition 8.7.11) is part of the existential
claim and is not discharged here.

`Γ` must carry the grading and action of the generators and `G` must be the Novikov grading
(Definition 7.7.3): for an unrelated `Γ` or `G` there need not be any Novikov carrier. -/
def HF08MFResolutionStatement (E : FA.EquivariantFlowCategoryDiagram Z P H)
    (A : FA.EquivariantCornerAtlas E) (orient : FA.CornerAtlas.EquivariantCoherentOrientation E A)
    (Γ : FA.GradedActionGroup H) (G : FA.GradedRingStr (FA.NovikovRing ℚ Γ)) : Prop :=
  (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
  (∀ k (x : FA.NovikovRing ℚ Γ), x ∈ G.piece k ↔ x.val ∈ FA.novikovPiece ℚ Γ.gr Γ.a k) →
  ∃ (F : EQ.MFResolutionFaceData (E := E) (A := A) («ω» := orient) (R := ℚ))
    (π : FA.SemiMap (EQ.mfResolutionSemiBase F) Z)
    (Ht : FA.DgNerveDiagram.{0,1,0} (EQ.mfResolutionSemiBase F) (FA.NovikovRing ℚ Γ) G)
    (e : ∀ v : (EQ.mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ FA.novikovSubmodule ℚ
        (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))),
    (∀ {n} (ρ : (EQ.mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (FA.topStdSimplex n)) ∧
    FA.boundaryLifting π ∧ FA.hornLifting π ∧
    (∀ v, EQ.IsMFNovikovCarrier E (v.toSemiMap.app 0 (FA.topStdSimplex 0)) (Ht.obj v) (e v)) ∧
    EQ.IsMFResolutionDiagram Ht e

/-- **Matrix coefficient of the new model** ((7.7.3), Definition 7.1.3; Proposition 8.7.11,
§8.7.4): the entry of the matrix of the lifted obstruction chain of a resolution cell `ρ`
between generators `p` (at the first vertex) and `q` (at the last vertex) of a simplex `σ` of
dimension `m`.  The degeneracy conditions of Definition 7.1.3 are spelled out: the triple
`(σ, p, q)` is allowed when the simplex is non-degenerate (`0 < m`) or the action strictly
increases (`action p < action q`); in both allowed cases the entry is `EQ.mfCoefficient` on
the corresponding flow triple, and otherwise the entry is `0`. -/
def HF08MFMatrixEntry {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z P H}
    {A : FA.EquivariantCornerAtlas E}
    {orient : FA.CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ}
    (ρ : EQ.MFAugmentedResolutionCell E A orient ℚ n)
    {m : ℕ} (σ : (FA.SemiBase.stdSimplex n).cell m)
    (p : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).vertex σ))
    (q : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).lastVertex σ)) :
    ℚ :=
  if hm : 0 < m then EQ.mfCoefficient ρ ⟨m, σ, p, q, Or.inl hm⟩
  else if ha : (FA.Generators.pullback ρ.toSemiMap.toHom P).action _ p <
      (FA.Generators.pullback ρ.toSemiMap.toHom P).action _ q then
    EQ.mfCoefficient ρ ⟨m, σ, p, q, Or.inr ha⟩
  else 0

/-- **Matrix readout regression** (Proposition 8.7.11 / §8.7.4, with (7.7.3) and
Definition 7.1.3): the matrix coefficients of §8.7.4 are the readout of the resolution.
(a) `HF08MFMatrixEntry` agrees with the EQ08 coefficient `EQ.mfCoefficientAt` on every simplex
and pair of generators; (b) on a degenerate simplex (`m = 0`) with non-increasing action the
entry vanishes, and on every allowed triple it is `EQ.mfCoefficient` on the corresponding flow
triple; (c) for every new-model resolution `F` carrying a nerve diagram `Ht` with Novikov
carriers `e`, `EQ.IsMFResolutionDiagram Ht e` holds iff the matrix of the differential
`(Ht.map ρ).toLinearMap` in the generator bases transported by `e` is the matrix of
`EQ.mfCoefficientAt ρ (topStdSimplex n)` — hence, by (a), of `HF08MFMatrixEntry` (finite sum
over the generators at the first vertex). -/
def HF08MFMatrixReadoutStatement (E : FA.EquivariantFlowCategoryDiagram Z P H)
    (A : FA.EquivariantCornerAtlas E) (orient : FA.CornerAtlas.EquivariantCoherentOrientation E A)
    (Γ : FA.GradedActionGroup H) (G : FA.GradedRingStr (FA.NovikovRing ℚ Γ)) : Prop :=
  (∀ {n : ℕ} (ρ : EQ.MFAugmentedResolutionCell E A orient ℚ n) {m : ℕ}
      (σ : (FA.SemiBase.stdSimplex n).cell m)
      (p : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).vertex σ))
      (q : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).lastVertex σ)),
      HF08MFMatrixEntry ρ σ p q = EQ.mfCoefficientAt ρ σ p q) ∧
  (∀ {n : ℕ} (ρ : EQ.MFAugmentedResolutionCell E A orient ℚ n) {m : ℕ}
      (σ : (FA.SemiBase.stdSimplex n).cell m)
      (p : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).vertex σ))
      (q : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).lastVertex σ)),
      m = 0 →
        ¬ ((FA.Generators.pullback ρ.toSemiMap.toHom P).action _ p <
          (FA.Generators.pullback ρ.toSemiMap.toHom P).action _ q) →
      HF08MFMatrixEntry ρ σ p q = 0) ∧
  (∀ {n : ℕ} (ρ : EQ.MFAugmentedResolutionCell E A orient ℚ n) {m : ℕ}
      (σ : (FA.SemiBase.stdSimplex n).cell m)
      (p : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).vertex σ))
      (q : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).lastVertex σ))
      (h : 0 < m ∨ (FA.Generators.pullback ρ.toSemiMap.toHom P).action _ p <
        (FA.Generators.pullback ρ.toSemiMap.toHom P).action _ q),
      HF08MFMatrixEntry ρ σ p q = EQ.mfCoefficient ρ ⟨m, σ, p, q, h⟩) ∧
  ∀ (F : EQ.MFResolutionFaceData (E := E) (A := A) («ω» := orient) (R := ℚ))
    (Ht : FA.DgNerveDiagram.{0,1,0} (EQ.mfResolutionSemiBase F) (FA.NovikovRing ℚ Γ) G)
    (e : ∀ v : (EQ.mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ FA.novikovSubmodule ℚ
        (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))),
    EQ.IsMFResolutionDiagram Ht e ↔
      ∀ {n : ℕ} (ρ : (EQ.mfResolutionSemiBase F).cell n)
        (x : (Ht.obj ((EQ.mfResolutionSemiBase F).vertex ρ)).carrier)
        (q : P.gen (((EQ.mfResolutionSemiBase F).lastVertex ρ).toSemiMap.app 0 (FA.topStdSimplex 0))),
        (e ((EQ.mfResolutionSemiBase F).lastVertex ρ) ((Ht.map ρ).toLinearMap x)).val q =
          ∑ᶠ p : P.gen (((EQ.mfResolutionSemiBase F).vertex ρ).toSemiMap.app 0 (FA.topStdSimplex 0)),
            (e ((EQ.mfResolutionSemiBase F).vertex ρ) x).val p *
              EQ.mfCoefficientAt ρ (FA.topStdSimplex n)
                (cast (congrArg P.gen (F.base_face ρ (fun _ => 0) (FA.strictMono_fin_one _)
                  (FA.topStdSimplex 0))) p)
                (cast (congrArg P.gen (F.base_face ρ (fun _ => Fin.last n) (FA.strictMono_fin_one _)
                  (FA.topStdSimplex 0))) q)

end MF

section MFDescent

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H]

/-- **Descent and invariance for the new model** (§8.7.4 with §7.7: Definition 7.7.3,
Definition 7.7.6, Lemma 7.7.5; cf. Remark 8.7.12): for *every* new-model resolution
`(F, π, Ht, e)` as in `HF08MFResolutionStatement`, the construction of §7 applies as written
and the descended homotopy-category diagram `H(Z)_{A,ω} : H0Diagram Z S G` over the graded
Novikov ring exists and is unique up to unique isomorphism in `H⁰(Ch_S)` — this uniqueness is
the invariance of the construction under the choice of resolution data.  The statement is made
directly on the MF resolution (not through the old model of §7.5).
Hypotheses kept as assumptions (never asserted here): `Z` is a simplicial set; at every vertex
there are regularity and orientation data satisfying `FA.DegenerateSystemConditions` on the
completely degenerate system; the diagonal spaces over degenerate simplices are regular
(`FA.DegenerateDiagonalRegular`: this ties the data to the atlas `A` and to `orient`), the
compatibility of the graded
action group with the grading and action of the diagram, the simplicial projection, the nerve
diagram relation, and the trivial Kan fibration (`FA.boundaryLifting`, `FA.hornLifting`) which
Proposition 8.7.11 provides for the resolution of §8.7.4. -/
def HF08MFDescentStatement (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : FA.EquivariantCornerAtlas E) (orient : FA.CornerAtlas.EquivariantCoherentOrientation E A)
    (Γ : FA.GradedActionGroup H) (G : FA.GradedRingStr (FA.NovikovRing ℚ Γ)) : Prop :=
  ∀ (F : EQ.MFResolutionFaceData (E := E) (A := A) («ω» := orient) (R := ℚ))
    (π : FA.SemiMap (EQ.mfResolutionSemiBase F) Z.toSemiBase)
    (Ht : FA.DgNerveDiagram.{0,1,0} (EQ.mfResolutionSemiBase F) (FA.NovikovRing ℚ Γ) G)
    (e : ∀ v : (EQ.mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ FA.novikovSubmodule ℚ
        (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))),
    (∀ v : Z.cell 0,
      ∃ (reg : ∀ p : P.gen v, Set (FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
            (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p))
        (regOr : ∀ p : P.gen v, FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
            (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p → ℚ),
        FA.DegenerateSystemConditions E (FA.degenerateSimplex Z v)
          (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) ℚ reg regOr) →
    FA.DegenerateDiagonalRegular E A orient →
    (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
    (∀ {n : ℕ} (ρ : (EQ.mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (FA.topStdSimplex n)) →
    EQ.IsMFResolutionDiagram Ht e →
    FA.boundaryLifting π →
    FA.hornLifting π →
    (∃ (Hdiag : FA.H0Diagram.{0, 0, 0} Z.toSemiBase (FA.NovikovRing ℚ Γ) G),
        Nonempty (FA.DescentComparison π Ht Hdiag)) ∧
    (∀ (H₁ H₂ : FA.H0Diagram.{0, 0, 0} Z.toSemiBase (FA.NovikovRing ℚ Γ) G)
        (c₁ : FA.DescentComparison π Ht H₁) (c₂ : FA.DescentComparison π Ht H₂),
      ∃ φ : FA.H0DiagramIso H₁ H₂,
        (∀ v : (EQ.mfResolutionSemiBase F).cell 0,
          FA.DgModule.ChainHomotopic
            ((φ.vertexIso (π.app 0 v)).toFun.comp (c₁.vertexIso v).toFun)
            (c₂.vertexIso v).toFun) ∧
        (∀ ψ : FA.H0DiagramIso H₁ H₂,
          (∀ v : (EQ.mfResolutionSemiBase F).cell 0,
            FA.DgModule.ChainHomotopic
              ((ψ.vertexIso (π.app 0 v)).toFun.comp (c₁.vertexIso v).toFun)
              (c₂.vertexIso v).toFun) →
          FA.H0DiagramIso.Equiv φ ψ))

end MFDescent

end ImplicitAtlas.Full.HF
end

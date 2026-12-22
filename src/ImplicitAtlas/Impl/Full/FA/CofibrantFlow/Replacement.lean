import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

/-! # Pardon, Definition 7.4.5 (pp.60–61)
The recursive equations use the strata of the input W, including when the
candidate Q is not yet known to have the same support. Only the values on
proper factors, and structure maps between their tensors, enter the top left
corner of (7.4.7). The conditions (i)–(iii) are separate conclusions.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {Z : SemiBase} {P : Generators Z} {R : Type} [CommRing R]
  (W Q : FModule (SuperComplex R) P) (t : FlowTriple P) (h : W.Supp t)

/-- Definition 7.4.5, assumptions (i) and (ii). No latching map assumption. -/
def ReplacementInput : Prop :=
  (∀ u, Cofibrant R (W.obj u)) ∧ (∀ u, Finite (Strata W u))

/-- The arrows of the upper-left diagram on W's indexing set. -/
def factorArrow {a b : Strata W t} (le : a ≤ b) :
    Q.tensorFactors a.1 ⟶ Q.tensorFactors b.1 :=
  Q.blockArrow (Classical.choice ((Strata.le_iff W a b).mp le))

theorem factorArrow_eq {a b : Strata W t} (le : a ≤ b) (c : FlowFactors.Coarsens a.1 b.1) :
    factorArrow W Q t le = Q.blockArrow c :=
  congrArg Q.blockArrow ((Classical.choice ((Strata.le_iff W a b).mp le)).witness_unique c)

def replacementBoundary : Strata.Boundary W t h ⥤ SuperComplex R where
  obj s := Q.tensorFactors s.1.1
  map {a b} f := factorArrow W Q t (show a.1 ≤ b.1 from leOfHom f)
  map_id a := (factorArrow_eq W Q t (le_refl a.1) (FlowFactors.Coarsens.refl a.1.1)).trans
    (Q.blockArrow_id _)
  map_comp {a b c} f g := by
    obtain ⟨u⟩ := (Strata.le_iff W a.1 b.1).mp (leOfHom f)
    obtain ⟨v⟩ := (Strata.le_iff W b.1 c.1).mp (leOfHom g)
    have ha : a.1 ≤ b.1 := leOfHom f
    have hb : b.1 ≤ c.1 := leOfHom g
    change factorArrow W Q t (ha.trans hb) = factorArrow W Q t ha ≫ factorArrow W Q t hb
    rw [factorArrow_eq W Q t (ha.trans hb) (u.trans v), factorArrow_eq W Q t ha u,
      factorArrow_eq W Q t hb v]
    exact ((Q.blockArrow_laws u).2 v).symm

/-- A map of candidate factors gives the vertical arrow on each summand of (7.4.7). -/
def factorProjection (π : Q ⟶ W) (s : Strata.Boundary W t h) :
    (replacementBoundary W Q t h).obj s ⟶ (W.boundaryDiagram t h).obj s :=
  tensorFamMap s.1.1.m (X := fun i => Q.obj (s.1.1.factor i))
    (Y := fun i => W.obj (s.1.1.factor i)) (fun i => π.app (s.1.1.factor i))

section Step
variable [HasColimit (replacementBoundary W Q t h)] [HasColimit (W.boundaryDiagram t h)]

/-- The diagonal is obtained by taking the colimit of the factor maps,
then composing with FA02's product/face map. -/
def replacementDiagonal (v : replacementBoundary W Q t h ⟶ W.boundaryDiagram t h) :
    colimit (replacementBoundary W Q t h) ⟶ W.obj t :=
  colimMap v ≫ W.boundaryMap t h

/-- The actual value in the induction step of (7.4.7). -/
def replacementStep (v : replacementBoundary W Q t h ⟶ W.boundaryDiagram t h) :
    SuperComplex R :=
  mappingCylinder (replacementDiagonal W Q t h v)

/-- The attaching maps and projection are fixed, not just the terms of the cylinder. -/
def IsReplacementStep (π : Q ⟶ W) : Prop :=
  ∃ v : replacementBoundary W Q t h ⟶ W.boundaryDiagram t h,
    (∀ s, v.app s = factorProjection W Q t h π s) ∧
    ∃ e : Q.obj t ≅ replacementStep W Q t h v,
      e.hom ≫ cylProj (replacementDiagonal W Q t h v) = π.app t ∧
      ∀ s : Strata.Boundary W t h, Q.compose s.1.1 ≫ e.hom =
        colimit.ι (replacementBoundary W Q t h) s ≫ cylIncl (replacementDiagonal W Q t h v)

end Step

/-- Equations defining Q by induction along factorPrec. Off the support,
use the zero complex. Each boundary diagram is finite by the input condition. -/
def ReplacementEquations (π : Q ⟶ W) : Prop :=
  (∀ u, ¬ W.Supp u → IsZero (Q.obj u)) ∧
  ∀ (u : FlowTriple P) (hu : W.Supp u),
    ∃ (_ : HasColimit (replacementBoundary W Q u hu)) (_ : HasColimit (W.boundaryDiagram u hu)),
      IsReplacementStep W Q u hu π

/-- The factor relation and all recursive calls of the step. -/
def replacementOrder_stmt : Prop :=
  W.ReplacementInput → WellFounded W.factorPrec ∧
    ∀ (u : FlowTriple P) (hu : W.Supp u) (s : Strata.Boundary W u hu)
      (j : Fin s.1.1.m), W.factorPrec (s.1.1.factor j) u

/-- Induction on supported triples: the recursive hypotheses concern exactly the
factors entering the boundary tensors of (7.4.7). -/
theorem replacementInduction (hw : W.ReplacementInput) (ho : W.replacementOrder_stmt)
    (S : FlowTriple P → Prop)
    (step : ∀ (u : FlowTriple P) (hu : W.Supp u),
      (∀ (s : Strata.Boundary W u hu) (j : Fin s.1.1.m), S (s.1.1.factor j)) → S u) :
    ∀ u, W.Supp u → S u := by
  obtain ⟨wf, earlier⟩ := ho hw
  intro u
  induction u using wf.induction with
  | h u ih =>
    intro hu
    exact step u hu (fun s j => ih _ (earlier u hu s j) (s.1.2 j))

/-- The graph of the replacement construction. No cofibrancy of Q, support equality,
surjectivity or quasi-isomorphism is built into this definition. -/
structure ReplacementSolution where
  obj : FModule (SuperComplex R) P
  projection : obj ⟶ W
  equations : ReplacementEquations W obj projection

/-- Conclusions (i)–(iii). -/
def ReplacementProperties (π : Q ⟶ W) : Prop :=
  Q.IsCofibrant ∧ (∀ u, Q.Supp u ↔ W.Supp u) ∧
    (∀ u i, Function.Surjective (lmap ((π.app u).f i))) ∧
    (∀ u i, IsIso ((Hf R i).map (π.app u)))

def replacementProperties_stmt (π : Q ⟶ W) : Prop :=
  W.ReplacementInput → ReplacementEquations W Q π → ReplacementProperties W Q π

/-- Functorial solution of the recursive equations on the full subcategory of inputs.
The projection is a natural transformation. -/
def replacementFunctor_stmt (R : Type) [CommRing R] {Z : SemiBase} (P : Generators Z) : Prop :=
  let D := {V : FModule (SuperComplex R) P // V.ReplacementInput}
  ∃ (F : D → FModule (SuperComplex R) P)
    (π : ∀ V : D, F V ⟶ V.val)
    (lift : ∀ V U : D, (V.val ⟶ U.val) → (F V ⟶ F U)),
    (∀ V, ReplacementEquations V.val (F V) (π V)) ∧
    (∀ V, lift V V (𝟙 V.val) = 𝟙 (F V)) ∧
    (∀ (V U T : D) (f : V.val ⟶ U.val) (g : U.val ⟶ T.val),
      lift V T (f ≫ g) = lift V U f ≫ lift U T g) ∧
    (∀ (V U : D) (f : V.val ⟶ U.val), lift V U f ≫ π U = π V ≫ f)

end ImplicitAtlas.Full.FA.FModule
end

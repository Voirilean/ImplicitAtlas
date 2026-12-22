import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactors
import ImplicitAtlas.Specs.Full.VA.CellStrata

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.2
(pp. 54–55): Definition 7.2.1 — flow category diagrams `X/Z•` over a semisimplicial set:
F-module spaces (Definition 7.1.4) with compact Hausdorff spaces, finite strata posets
`S_X(σ,p,q)` (Definition 7.1.7), stratifications compatible with the product/face maps such that
(7.1.6) is a homeomorphism onto the closed stratum, the finiteness properties (iv)–(v), the
pullback along a map of semisimplicial sets, and `H`-equivariant flow category diagrams (vi)–(viii).
Card FA03A (SPEC). Definitions and statements; nothing is assumed beyond Definition 7.2.1.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open CategoryTheory MonoidalCategory

variable {Z : SemiBase} {P : Generators Z}

/-- Definition 7.2.1 (iv)–(v) for a family of spaces `X p q` indexed by source and target generators
with actions `a` and `b`: (iv) for every source `p` and every `M`, only finitely many targets `q`
with `X p q ≠ ∅` satisfy `b q < a p + M`; (v) the differences `b q − a p` over all nonempty
`X p q` are bounded below (`inf > −∞`). -/
def flowFiniteness {P Q : Type*} (a : P → ℝ) (b : Q → ℝ) (X : P → Q → Type*) : Prop :=
  (∀ (p : P) (M : ℝ), {q | Nonempty (X p q) ∧ b q < a p + M}.Finite) ∧
  (∃ L : ℝ, ∀ p q, Nonempty (X p q) → L ≤ b q - a p)

open scoped Classical in
/-- The space `X(σ,p,q)` of an F-module space over a fixed simplex `σ`, interpreted as empty when
`(σ,p,q)` is not an admissible triple (Definition 7.1.3: `dim σ > 0` or `a(p) < a(q)`). -/
def FModule.space (W : FModule TopCat P) {n : ℕ} (σ : Z.cell n) (p : P.gen (Z.vertex σ))
    (q : P.gen (Z.lastVertex σ)) : Type :=
  if h : 0 < n ∨ P.action _ p < P.action _ q then ↥(W.obj ⟨n, σ, p, q, h⟩) else Empty

/-- Definition 7.2.1 (ii)–(v): a flow category diagram over `Z` with set of generators `P/Z₀`
(Definition 7.1.2). -/
structure FlowCategoryDiagram (Z : SemiBase) (P : Generators Z) where
  /-- The underlying F-module space `X` (Definition 7.1.4, in the category of spaces). -/
  X : FModule TopCat P
  /-- (ii) each `X(σ,p,q)` is compact. -/
  compactSpace : ∀ t : FlowTriple P, CompactSpace ↥(X.obj t)
  /-- (ii) each `X(σ,p,q)` is Hausdorff. -/
  t2Space : ∀ t : FlowTriple P, T2Space ↥(X.obj t)
  /-- (ii) each `S_X(σ,p,q)` is finite. -/
  strataFinite : ∀ t : FlowTriple P, Finite (X.Strata t)
  /-- (iii) the stratification of `X(σ,p,q)` by `S_X(σ,p,q)` (stratification in the sense of
  Definition 6.1.1, as required for Definition 7.2.4). -/
  stratification : ∀ t : FlowTriple P, VA.Stratification ↥(X.obj t) (X.Strata t)
  /-- (iii) the boundary of `X(σ,p,q)` is the union of the strata of positive codimension
  (`∂S_X(σ,p,q) = S_X(σ,p,q) ∖ {stop}`, cf. (7.1.7), (7.2.2)–(7.2.3)). -/
  stratification_boundary : ∀ t : FlowTriple P, (stratification t).boundary = {s | 0 < s.codim}
  /-- (iii), (7.2.4): `dim s = gr(q) − gr(p) + dim σ − 1 − codim s`. -/
  stratification_dim : ∀ (t : FlowTriple P) (s : X.Strata t),
    (stratification t).dim s = P.grade (Z.lastVertex t.σ) t.q - P.grade (Z.vertex t.σ) t.p
      + (t.n : ℤ) - 1 - (s.codim : ℤ)
  /-- (iii) `X(σ,p,q,s) → X(σ,p,q)` (the map (7.1.6)) is a homeomorphism onto `X(σ,p,q)_{≤s}`. -/
  stratumHomeo : ∀ (t : FlowTriple P) (s : X.Strata t),
    ∃ e : Homeomorph ↥(X.tensorFactors s.1) ↥(VA.closedStratum (stratification t) s),
      ∀ x, (e x : ↥(X.obj t)) = X.compose s.1 x
  /-- (iii) compatibility with the face maps (7.1.2). -/
  level_face : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
      (x : ↥(X.obj (t.omit k h0 hn))),
      (stratification t).level (X.face t k h0 hn x) =
        FModule.Strata.innerFace X t k h0 hn ((stratification (t.omit k h0 hn)).level x)
  /-- (iii) compatibility with the product maps (7.1.1). -/
  level_prod : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
      (x : ↥(X.obj (t.left k q hl))) (y : ↥(X.obj (t.right k q hr))),
      (stratification t).level
          (X.prod t k q hl hr ((TopCat.tensorHomeo (X.obj (t.left k q hl)) (X.obj (t.right k q hr))).symm
            (x, y))) =
        FModule.Strata.product X t k q hl hr ((stratification (t.left k q hl)).level x)
          ((stratification (t.right k q hr)).level y)
  /-- (iv)–(v): for every simplex `σ` the family `X(σ,p,q)` (empty for inadmissible triples)
  satisfies Definition 7.2.1 (iv)–(v) with respect to the action `a` of the generators. -/
  finiteness : ∀ (n : ℕ) (σ : Z.cell n),
    flowFiniteness (P := P.gen (Z.vertex σ)) (Q := P.gen (Z.lastVertex σ))
      (fun p => P.action _ p) (fun q => P.action _ q) (X.space σ)

/-- Definition 7.2.1 (pullback): for a map of semisimplicial sets `f : Y• → Z•`, the pullback
`f * X / Y•` is a flow category diagram over `Y•` whose spaces, strata and closed strata are those
of the image triples over `Z` (`X(fσ,p,q) := X(σ,p,q)`, Definition 7.1.4). Existence is to be
proved downstream. -/
def FlowCategoryDiagram.PullbackStatement {Y Z : SemiBase} (f : SemiBase.Hom Y Z)
    (P : Generators Z) (D : FlowCategoryDiagram Z P) : Prop :=
  ∃ E : FlowCategoryDiagram Y (Generators.pullback f P),
    ∀ t : FlowTriple (Generators.pullback f P),
      ∃ κ : E.X.Strata t ≃o D.X.Strata (FlowTriple.along f t),
        (∀ s : E.X.Strata t, (κ s).codim = s.codim ∧
          Nonempty (↥(VA.closedStratum (E.stratification t) s) ≃ₜ
            ↥(VA.closedStratum (D.stratification (FlowTriple.along f t)) (κ s)))) ∧
        Nonempty (↥(E.X.obj t) ≃ₜ ↥(D.X.obj (FlowTriple.along f t)))

/-- Definition 7.2.1 (vi), (viii): a free action of `H` on the set of generators `P/Z₀` (fiberwise
over the vertices of `Z`), together with homomorphisms `gr : H → ℤ` and `a : H → ℝ` such that
`gr(hp) = gr(h) + gr(p)` and `a(hp) = a(h) + a(p)`. -/
structure GeneratorAction (Z : SemiBase) (P : Generators Z) (H : Type) [Group H] where
  /-- `h · p ∈ P_z` for `p ∈ P_z`. -/
  act : ∀ z : Z.cell 0, H → P.gen z → P.gen z
  act_one : ∀ (z : Z.cell 0) (p : P.gen z), act z 1 p = p
  act_mul : ∀ (z : Z.cell 0) (g h : H) (p : P.gen z), act z (g * h) p = act z g (act z h p)
  /-- (vi) the action is free. -/
  free : ∀ (z : Z.cell 0) (g : H) (p : P.gen z), act z g p = p → g = 1
  /-- (viii) the homomorphisms `gr : H → ℤ` and `a : H → ℝ`. -/
  gr : H → ℤ
  a : H → ℝ
  grade_act : ∀ (z : Z.cell 0) (g : H) (p : P.gen z), P.grade z (act z g p) = gr g + P.grade z p
  action_act : ∀ (z : Z.cell 0) (g : H) (p : P.gen z), P.action z (act z g p) = a g + P.action z p
  /-- (viii) gr and  are homomorphisms H → ℤ, H → ℝ. -/
  gr_hom : ∀ g h : H, gr (g * h) = gr g + gr h
  a_hom : ∀ g h : H, a (g * h) = a g + a h

variable {H : Type} [Group H]

/-- (vii) The action of `h ∈ H` on the triples `(σ,p,q)`: `(σ,p,q) ↦ (σ,hp,hq)`. -/
def GeneratorAction.triple (ρ : GeneratorAction Z P H) (g : H) (t : FlowTriple P) : FlowTriple P :=
  ⟨t.n, t.σ, ρ.act _ g t.p, ρ.act _ g t.q, by
    rcases t.allowed with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [ρ.action_act _ g t.p, ρ.action_act _ g t.q]
      linarith⟩

theorem GeneratorAction.triple_one (ρ : GeneratorAction Z P H) (t : FlowTriple P) :
    ρ.triple 1 t = t := by
  cases t
  simp only [GeneratorAction.triple, ρ.act_one]

theorem GeneratorAction.triple_mul (ρ : GeneratorAction Z P H) (g h : H) (t : FlowTriple P) :
    ρ.triple (g * h) t = ρ.triple g (ρ.triple h t) := by
  cases t
  simp only [GeneratorAction.triple, ρ.act_mul]

/-- Definition 7.2.1 (vi)–(viii): an `H`-equivariant flow category diagram. -/
structure EquivariantFlowCategoryDiagram (Z : SemiBase) (P : Generators Z) (H : Type) [Group H]
    extends FlowCategoryDiagram Z P where
  /-- (vi), (viii): the free `H`-action on the generators with its shifts of grading and action. -/
  gen : GeneratorAction Z P H
  /-- (vii) the action of `H` on `X`: maps `h : X(σ,p,q) → X(σ,hp,hq)`. -/
  act : (g : H) → (t : FlowTriple P) → ↥(X.obj t) → ↥(X.obj (gen.triple g t))
  act_one : ∀ (t : FlowTriple P) (x : ↥(X.obj t)),
    act 1 t x = cast (congrArg (fun t : FlowTriple P => ↥(X.obj t)) (gen.triple_one t).symm) x
  act_mul : ∀ (g h : H) (t : FlowTriple P) (x : ↥(X.obj t)),
    act (g * h) t x =
      cast (congrArg (fun t : FlowTriple P => ↥(X.obj t)) (gen.triple_mul g h t).symm)
        (act g _ (act h t x))
  /-- (vii) compatibility with the face maps: `h` commutes with every face map (7.1.2). -/
  act_face : ∀ (g : H) (T X' : FlowTriple P) (d : FaceDatum T X') (x : ↥(X.obj X')),
    ∃ d' : FaceDatum (gen.triple g T) (gen.triple g X'), d'.k = d.k ∧
      act g T (X.toFModuleData.faceMap d x) = X.toFModuleData.faceMap d' (act g X' x)
  /-- (vii) compatibility with the product maps: `h` commutes with every product map (7.1.1). -/
  act_prod : ∀ (g : H) (T A B : FlowTriple P) (d : ProdDatum T A B) (x : ↥(X.obj A)) (y : ↥(X.obj B)),
    ∃ d' : ProdDatum (gen.triple g T) (gen.triple g A) (gen.triple g B),
      d'.k = d.k ∧ HEq d'.q (gen.act _ g d.q) ∧
      act g T (X.toFModuleData.prodMap d ((TopCat.tensorHomeo (X.obj A) (X.obj B)).symm (x, y))) =
        X.toFModuleData.prodMap d'
          ((TopCat.tensorHomeo (X.obj (gen.triple g A)) (X.obj (gen.triple g B))).symm
            (act g A x, act g B y))
  /-- The action of `H` on the strata posets `S_X(σ,p,q)` induced by the action on the generators. -/
  strataAct : (g : H) → {t : FlowTriple P} → X.Strata t → X.Strata (gen.triple g t)
  strataAct_one : ∀ {t : FlowTriple P} (s : X.Strata t),
    strataAct 1 s = cast (congrArg (fun t : FlowTriple P => X.Strata t) (gen.triple_one t).symm) s
  strataAct_mul : ∀ (g h : H) {t : FlowTriple P} (s : X.Strata t),
    strataAct (g * h) s =
      cast (congrArg (fun t : FlowTriple P => X.Strata t) (gen.triple_mul g h t).symm)
        (strataAct g (strataAct h s))
  /-- (vii) the action on `X` is compatible with the stratifications. -/
  strataAct_level : ∀ (g : H) (t : FlowTriple P) (x : ↥(X.obj t)),
    (stratification (gen.triple g t)).level (act g t x) = strataAct g ((stratification t).level x)
  /-- (vii) the action on the strata posets is by order-preserving maps. -/
  strataAct_mono : ∀ (g : H) {t : FlowTriple P} {s s' : X.Strata t}, s ≤ s' → strataAct g s ≤ strataAct g s'

/-- (vii) the action of `H` preserves the support: the generators act on the strata posets. -/
theorem EquivariantFlowCategoryDiagram.suppAct (E : EquivariantFlowCategoryDiagram Z P H) (g : H)
    (t : FlowTriple P) (h : E.X.Supp t) : E.X.Supp (E.gen.triple g t) := by
  rw [← FModule.Strata.nonempty_iff]
  exact ⟨E.strataAct g (FModule.Strata.top E.X t h)⟩

end ImplicitAtlas.Full.FA
end

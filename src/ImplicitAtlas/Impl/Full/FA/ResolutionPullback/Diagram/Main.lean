import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Basic
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting

/-!
Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6),
Definition 7.2.1: the canonical pullback of an equivariant flow category diagram, its
identification of spaces, strata, stratifications and action with those at the image triples, and
its compatibility with composition along faces of standard simplices.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

open CategoryTheory MonoidalCategory FlowFactors

section Ext

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

theorem fmodule_eq_of_data {W W' : FModule TopCat P} (h : W.toFModuleData = W'.toFModuleData) :
    W = W' := by
  cases W
  cases W'
  cases h
  rfl

theorem strata_heq {W W' : FModule TopCat P} (h : W = W') {t : FlowTriple P} (a : W.Strata t)
    (b : W'.Strata t) (hv : a.1 = b.1) : HEq a b := by
  subst h
  exact heq_of_eq (Subtype.ext hv)

theorem strata_val_of_heq {W W' : FModule TopCat P} (h : W = W') {t : FlowTriple P}
    (a : W.Strata t) (b : W'.Strata t) (hab : HEq a b) : a.1 = b.1 := by
  subst h
  exact congrArg Subtype.val (eq_of_heq hab)

/-- An equivariant flow category diagram is determined by its F-module, levels and action. -/
theorem diagram_ext (A B : EquivariantFlowCategoryDiagram Z P H) (hX : A.X = B.X)
    (hlevel : ∀ t (x : A.X.obj t) (x' : B.X.obj t), HEq x x' →
      HEq ((A.stratification t).level x) ((B.stratification t).level x'))
    (hgen : A.gen = B.gen)
    (hact : ∀ g t (x : A.X.obj t) (x' : B.X.obj t), HEq x x' → HEq (A.act g t x) (B.act g t x'))
    (hstrata : ∀ g t (s : A.X.Strata t) (s' : B.X.Strata t), HEq s s' →
      HEq (A.strataAct g s) (B.strataAct g s')) : A = B := by
  obtain ⟨⟨X, cs, t2, sf, st, sb, sd, sh, lf, lp, fin⟩, gen, act, a1, am, af, ap, sa, sa1, sam,
    sal, samono⟩ := A
  obtain ⟨⟨X', cs', t2', sf', st', sb', sd', sh', lf', lp', fin'⟩, gen', act', a1', am', af',
    ap', sa', sa1', sam', sal', samono'⟩ := B
  change X = X' at hX
  change gen = gen' at hgen
  subst hX hgen
  have est : st = st' := by
    funext t
    have h1 : (st t).level = (st' t).level :=
      funext fun x => eq_of_heq (hlevel t x x HEq.rfl)
    have h2 : (st t).boundary = (st' t).boundary := (sb t).trans (sb' t).symm
    have h3 : (st t).dim = (st' t).dim := funext fun s => (sd t s).trans (sd' t s).symm
    revert h1 h2 h3
    cases st t
    cases st' t
    intro h1 h2 h3
    cases h1
    cases h2
    cases h3
    rfl
  have eact : act = act' := by
    funext g t x
    exact eq_of_heq (hact g t x x HEq.rfl)
  have esa : @sa = @sa' := by
    funext g t s
    exact eq_of_heq (hstrata g t s s HEq.rfl)
  subst est eact
  cases esa
  rfl

end Ext

section Comp

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable (E : EquivariantFlowCategoryDiagram Z P H) {m k : ℕ}
variable (f : SemiBase.Hom (SemiBase.stdSimplex m) Z) (g : Fin (k + 1) → Fin (m + 1))
variable (hg : StrictMono g)

/-- The face inclusion `Δ^k → Δ^m`. -/
def faceHom : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) :=
  ⟨fun τ => ⟨g ∘ τ.1, hg.comp τ.2⟩, fun _ _ _ => rfl⟩

theorem diagram_comp_X :
    (diagram (diagram E f) (faceHom g hg)).X =
      (diagram E (SemiBase.Hom.comp f (faceHom g hg))).X := by
  have h : (diagram (diagram E f) (faceHom g hg)).X.prod =
      (diagram E (SemiBase.Hom.comp f (faceHom g hg))).X.prod := by
    funext t k q hl hr
    show (eqToHom _ ⊗ eqToHom _) ≫ ((eqToHom _ ⊗ eqToHom _) ≫ E.X.prod _ _ _ _ _) =
      (eqToHom _ ⊗ eqToHom _) ≫ E.X.prod _ _ _ _ _
    rw [← Category.assoc, ← tensor_comp, eqToHom_trans, eqToHom_trans]
    rfl
  apply fmodule_eq_of_data
  exact congrArg (fun p => FModuleData.mk
    (diagram (diagram E f) (faceHom g hg)).X.obj p
    (diagram (diagram E f) (faceHom g hg)).X.face) h

theorem diagram_comp :
    diagram (diagram E f) (faceHom g hg) =
      diagram E (SemiBase.Hom.comp f (faceHom g hg)) := by
  have hX := diagram_comp_X E f g hg
  refine diagram_ext _ _ hX (fun t x x' h => ?_) rfl (fun a t x x' h => ?_)
    (fun a t s s' h => ?_)
  · obtain rfl : x = x' := eq_of_heq h
    exact strata_heq hX _ _ rfl
  · obtain rfl : x = x' := eq_of_heq h
    exact (pullAct_heq (diagram E f) (faceHom g hg) a t x).trans
      ((pullAct_heq E f a (t.along (faceHom g hg)) x).trans
        (pullAct_heq E (SemiBase.Hom.comp f (faceHom g hg)) a t x).symm)
  · have hv := strata_val_of_heq hX s s' h
    refine strata_heq hX _ _ ?_
    obtain ⟨u, hu⟩ := s
    obtain ⟨u', hu'⟩ := s'
    change u = u' at hv
    subst hv
    rfl

end Comp

end ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

namespace ImplicitAtlas.Full.FA.ResolutionPullback

open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

theorem diagram_proved :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (E : EquivariantFlowCategoryDiagram Z P H),
      (∀ {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z),
        (ResolutionPullback.diagram E f).toFlowCategoryDiagram.X =
          E.toFlowCategoryDiagram.X.pullback f ∧
        (∀ (z : Y.cell 0) (g : H) (p : (Generators.pullback f P).gen z),
          (ResolutionPullback.diagram E f).gen.act z g p = E.gen.act (f.app z) g p) ∧
        (ResolutionPullback.diagram E f).gen.gr = E.gen.gr ∧
        (ResolutionPullback.diagram E f).gen.a = E.gen.a ∧
        ∃ κ : ∀ t : FlowTriple (Generators.pullback f P),
            (ResolutionPullback.diagram E f).X.Strata t ≃o E.X.Strata (t.along f),
          (∀ t (s : (ResolutionPullback.diagram E f).X.Strata t),
            IsPullbackStratum f s.1 (κ t s).1) ∧
          (∀ t (x : (ResolutionPullback.diagram E f).X.obj t) (x' : E.X.obj (t.along f)),
            HEq x x' → (E.stratification (t.along f)).level x' =
              κ t (((ResolutionPullback.diagram E f).stratification t).level x)) ∧
          (∀ (g : H) t (x : (ResolutionPullback.diagram E f).X.obj t) (x' : E.X.obj (t.along f)),
            HEq x x' → HEq ((ResolutionPullback.diagram E f).act g t x) (E.act g (t.along f) x')) ∧
          (∀ (g : H) t (s : (ResolutionPullback.diagram E f).X.Strata t),
            HEq (κ _ ((ResolutionPullback.diagram E f).strataAct g s)) (E.strataAct g (κ t s)))) ∧
      (∀ {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z) (g : Fin (k + 1) → Fin (m + 1))
          (hg : StrictMono g),
        let δ : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) :=
          ⟨fun τ => ⟨g ∘ τ.1, hg.comp τ.2⟩, fun _ _ _ => rfl⟩
        ResolutionPullback.diagram (ResolutionPullback.diagram E f) δ =
          ResolutionPullback.diagram E (SemiBase.Hom.comp f δ)) := by
  intro Z P H _ E
  constructor
  · intro Y f
    refine ⟨rfl, fun _ _ _ => rfl, rfl, rfl, kappa E f, fun t s => ?_, fun t x x' h => ?_,
      fun g t x x' h => ?_, fun g t s => ?_⟩
    · exact isPullbackStratum_alongF f s.1
    · obtain rfl : x = x' := eq_of_heq h
      exact ((kappa E f t).apply_symm_apply _).symm
    · obtain rfl : x = x' := eq_of_heq h
      exact pullAct_heq E f g t x
    · exact kappa_pullStrataAct E f g s
  · intro m k f g hg δ
    exact diagram_comp E f g hg

end ImplicitAtlas.Full.FA.ResolutionPullback

end

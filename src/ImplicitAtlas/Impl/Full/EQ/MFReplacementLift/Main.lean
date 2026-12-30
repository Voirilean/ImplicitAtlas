import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Assembly
import ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness.Basic

/-!
# Constant coefficients and compatible lifts for MF obstruction systems

Pardon, §§7.3–7.5 and (8.7.23)–(8.7.25). The inputs to the equivariant
construction include both the action on the obstruction module and the
invariance of the pushed chains.
-/

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096
open ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression
  (constModule constEquiv constModule_vanish constModule_prod trivialAction)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness (flagSum_free)

namespace ImplicitAtlas.Full.EQ.MFReplacementLift

/-- The tensor unit realizes the constant F-module over any coefficient ring. -/
theorem constantModule :
  (∀ {Z : SemiBase.{0}}
      (P : Generators.{0,0} Z) (R : Type) [CommRing R],
    ∃ (K : FModule (SuperComplex R) P) (e : ∀ t, R ≃ₗ[R] (K.obj t).X 0),
      (∀ t (i : ℤ), i ≠ 0 → Subsingleton ↥((K.obj t).X i)) ∧
      (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
        (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
        (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (a b : R),
        ((K.prod t k q hl hr).f 0).hom
          (FreeResolution.tensorElem _ _ 0 0 0 rfl (e (t.left k q hl) a)
            (e (t.right k q hr) b)) = e t (a * b)) ∧
      (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (a : R),
        ((K.face t k h0 hn).f 0).hom (e (t.omit k h0 hn) a) = e t a)) := by
  intro Z P R inst
  exact ⟨constModule R P, fun _ => constEquiv R, fun _ i hi => constModule_vanish i hi,
    fun _ _ _ _ _ a b => constModule_prod a b, fun _ _ _ _ _ => rfl⟩

private theorem freeOfIso {R : Type} [CommRing R] {A B : SuperComplex R}
    (e : A ≅ B) (n : ℤ) (h : Module.Free R (B.X n)) : Module.Free R (A.X n) := by
  let en : A.X n ≅ B.X n :=
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n).mapIso e
  letI := h
  exact Module.Free.of_equiv en.toLinearEquiv.symm

/-- Evaluate the two given isomorphisms degreewise, before and after the flag sum. -/
theorem totalCofibrant :
  (∀ {R : Type} [CommRing R]
      {S : Type} [PartialOrder S] [Fintype S] (D : HA.Diagram R S)
      (C : SuperComplex R) (B : S → SuperComplex R),
    (C ≅ HA.totalDiagram D) → (∀ s u (h : s ≤ u), D.obj s u h ≅ B u) →
    (∀ u (n : ℤ), Module.Free R ((B u).X n)) → Cofibrant R C) := by
  intro R inst S order finite D C B e term free n
  have h : ∀ s u (p : s ≤ u) (i : ℤ), Module.Free R ((D.obj s u p).X i) :=
    fun s u p i => freeOfIso (term s u p) i (free u i)
  haveI : Module.Free R (C.X n) := freeOfIso e n (flagSum_free R D h n)
  infer_instance

/-- Lift the pushed chain system using the action on the very same replacement. -/
theorem replacementLift :
  (∀ {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {R : Type} [CommRing R] {H : Type} [Group H]
      (ρ : GeneratorAction Z P H)
      {V W : FModule (SuperComplex R) P} (sStar : FModule.Hom V W)
      (c : Resolution.ChainSystemData V FreeResolution.cochainDegree)
      (b : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t)),
    (∀ t, Cofibrant R (W.obj t)) → (∀ t, Finite (W.Strata t)) →
    (
      (∀ t, HEq (b 1 t) (𝟙 (W.obj t))) ∧
      (∀ g h t, HEq (b (g * h) t) (b h t ≫ b g (ρ.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
        W.toFModuleData.faceMap d ≫ b g T = b g U ≫ W.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
        W.toFModuleData.prodMap d ≫ b g T = (b g U ⊗ b g V) ≫ W.toFModuleData.prodMap d')) →
    (∀ g t, HEq (((b g t).f (FreeResolution.cochainDegree t)).hom
      ((ResolutionExistence.push sStar c).chain t))
      ((ResolutionExistence.push sStar c).chain (ρ.triple g t))) →
    (
      (∀ g : H, Even (ρ.gr g)) ∨
        ((∀ (T U V : FlowTriple P), ProdDatum T U V → (ResolutionExistence.push sStar c).chain U = 0 ∨ (ResolutionExistence.push sStar c).chain V = 0) ∧
          (∀ (T X : FlowTriple P), FaceDatum T X → (ResolutionExistence.push sStar c).chain X = 0))) →
    ∃ (r : W.CofibrantReplacement)
      (a : ∀ (g : H) (t : FlowTriple P), r.Q.obj t ⟶ r.Q.obj (ρ.triple g t))
      (l : Resolution.ChainSystemData r.Q FreeResolution.cochainDegree),
      (
      (∀ t, HEq (a 1 t) (𝟙 (r.Q.obj t))) ∧
      (∀ g h t, HEq (a (g * h) t) (a h t ≫ a g (ρ.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
        r.Q.toFModuleData.faceMap d ≫ a g T = a g U ≫ r.Q.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
        r.Q.toFModuleData.prodMap d ≫ a g T = (a g U ⊗ a g V) ≫ r.Q.toFModuleData.prodMap d')) ∧
      (∀ g t, r.π.app t ≫ b g t = a g t ≫ r.π.app (ρ.triple g t)) ∧
      (∀ t, ((r.π.app t).f (FreeResolution.cochainDegree t)).hom (l.chain t) =
        ((sStar.app t).f (FreeResolution.cochainDegree t)).hom (c.chain t)) ∧
      (∀ g t, HEq (((a g t).f (FreeResolution.cochainDegree t)).hom (l.chain t))
        (l.chain (ρ.triple g t)))) := by
  intro Z P R inst H grp ρ V W sStar c b hcof hfin laws hinv cases
  obtain ⟨b1, bm, bf, bp⟩ := laws
  obtain ⟨r, a, a1, am, af, ap, hπ⟩ :=
    CofibrantExists.exists_equivariant ρ W hcof hfin b b1 bm bf bp
  obtain ⟨l, hl, hi⟩ :=
    SystemLift.exists_lift ρ r.Q W r.π r.surj r.qis (ResolutionExistence.finite_Q r hfin)
      (ResolutionExistence.push sStar c) a b a1 am af ap hπ hinv cases
  exact ⟨r, a, l, ⟨a1, am, af, ap⟩, hπ, hl, hi⟩

private theorem faceUnique {Z : SemiBase.{0}} {P : Generators.{0,0} Z}
    {T U : FlowTriple P} (d e : FaceDatum T U) (hk : e.k.val = d.k.val) : e = d := by
  obtain ⟨k, _, _, _⟩ := d
  obtain ⟨j, _, _, _⟩ := e
  have h : j = k := Fin.ext hk
  subst j
  rfl

private theorem prodUnique {Z : SemiBase.{0}} {P : Generators.{0,0} Z}
    {T U V : FlowTriple P} (d e : ProdDatum T U V) (hk : e.k.val = d.k.val)
    (hq : HEq e.q d.q) : e = d := by
  obtain ⟨k, q, _, _, _, _⟩ := d
  obtain ⟨j, r, _, _, _, _⟩ := e
  have h : j = k := Fin.ext hk
  subst j
  have hr : r = q := eq_of_heq hq
  subst r
  rfl

/-- The trivial group acts freely on generators and has zero grading shift. -/
theorem ordinary :
  (∀ {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {R : Type} [CommRing R]
      {V W : FModule (SuperComplex R) P} (sStar : FModule.Hom V W)
      (c : Resolution.ChainSystemData V FreeResolution.cochainDegree),
    (∀ t, Cofibrant R (W.obj t)) → (∀ t, Finite (W.Strata t)) →
    ∃ (r : W.CofibrantReplacement)
      (l : Resolution.ChainSystemData r.Q FreeResolution.cochainDegree),
      ∀ t, ((r.π.app t).f (FreeResolution.cochainDegree t)).hom (l.chain t) =
        ((sStar.app t).f (FreeResolution.cochainDegree t)).hom (c.chain t)) := by
  intro Z P R inst V W sStar c hcof hfin
  let ρ : GeneratorAction Z P PUnit := trivialAction
  let b : ∀ (g : PUnit) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t) :=
    fun _ t => 𝟙 (W.obj t)
  have hm : ∀ g h t, HEq (b (g * h) t) (b h t ≫ b g (ρ.triple h t)) := by
    intro g h t
    exact heq_of_eq (Category.id_comp (𝟙 (W.obj t))).symm
  have hf : ∀ g T U (d : FaceDatum T U) (e : FaceDatum (ρ.triple g T) (ρ.triple g U)),
      e.k.val = d.k.val →
      W.toFModuleData.faceMap d ≫ b g T = b g U ≫ W.toFModuleData.faceMap e := by
    intro g T U d e hk
    change W.toFModuleData.faceMap d ≫ 𝟙 _ = 𝟙 _ ≫ W.toFModuleData.faceMap e
    rw [Category.comp_id, Category.id_comp, faceUnique d e hk]
  have hp : ∀ g T U V (d : ProdDatum T U V)
      (e : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
      e.k.val = d.k.val → HEq e.q (ρ.act _ g d.q) →
      W.toFModuleData.prodMap d ≫ b g T =
        (b g U ⊗ b g V) ≫ W.toFModuleData.prodMap e := by
    intro g T U V d e hk hq
    change W.toFModuleData.prodMap d ≫ 𝟙 _ = (𝟙 _ ⊗ 𝟙 _) ≫ W.toFModuleData.prodMap e
    rw [Category.comp_id, MonoidalCategory.tensor_id, Category.id_comp, prodUnique d e hk hq]
  obtain ⟨r, _, l, _, _, hπ, _⟩ :=
    replacementLift ρ sStar c b hcof hfin ⟨fun _ => HEq.rfl, hm, hf, hp⟩
      (fun _ _ => HEq.rfl) (.inl fun _ => Even.zero)
  exact ⟨r, l, hπ⟩

/-- Constant coefficients, projectivity of the total complex, and both lifting results. -/
theorem proved :
  (∀ {Z : SemiBase.{0}}
      (P : Generators.{0,0} Z) (R : Type) [CommRing R],
    ∃ (K : FModule (SuperComplex R) P) (e : ∀ t, R ≃ₗ[R] (K.obj t).X 0),
      (∀ t (i : ℤ), i ≠ 0 → Subsingleton ↥((K.obj t).X i)) ∧
      (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
        (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
        (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (a b : R),
        ((K.prod t k q hl hr).f 0).hom
          (FreeResolution.tensorElem _ _ 0 0 0 rfl (e (t.left k q hl) a)
            (e (t.right k q hr) b)) = e t (a * b)) ∧
      (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (a : R),
        ((K.face t k h0 hn).f 0).hom (e (t.omit k h0 hn) a) = e t a)) ∧
  (∀ {R : Type} [CommRing R]
      {S : Type} [PartialOrder S] [Fintype S] (D : HA.Diagram R S)
      (C : SuperComplex R) (B : S → SuperComplex R),
    (C ≅ HA.totalDiagram D) → (∀ s u (h : s ≤ u), D.obj s u h ≅ B u) →
    (∀ u (n : ℤ), Module.Free R ((B u).X n)) → Cofibrant R C) ∧
  (∀ {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {R : Type} [CommRing R]
      {V W : FModule (SuperComplex R) P} (sStar : FModule.Hom V W)
      (c : Resolution.ChainSystemData V FreeResolution.cochainDegree),
    (∀ t, Cofibrant R (W.obj t)) → (∀ t, Finite (W.Strata t)) →
    ∃ (r : W.CofibrantReplacement)
      (l : Resolution.ChainSystemData r.Q FreeResolution.cochainDegree),
      ∀ t, ((r.π.app t).f (FreeResolution.cochainDegree t)).hom (l.chain t) =
        ((sStar.app t).f (FreeResolution.cochainDegree t)).hom (c.chain t)) ∧
  (∀ {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {R : Type} [CommRing R] {H : Type} [Group H]
      (ρ : GeneratorAction Z P H)
      {V W : FModule (SuperComplex R) P} (sStar : FModule.Hom V W)
      (c : Resolution.ChainSystemData V FreeResolution.cochainDegree)
      (b : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t)),
    (∀ t, Cofibrant R (W.obj t)) → (∀ t, Finite (W.Strata t)) →
    (
      (∀ t, HEq (b 1 t) (𝟙 (W.obj t))) ∧
      (∀ g h t, HEq (b (g * h) t) (b h t ≫ b g (ρ.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
        W.toFModuleData.faceMap d ≫ b g T = b g U ≫ W.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
        W.toFModuleData.prodMap d ≫ b g T = (b g U ⊗ b g V) ≫ W.toFModuleData.prodMap d')) →
    (∀ g t, HEq (((b g t).f (FreeResolution.cochainDegree t)).hom
      ((ResolutionExistence.push sStar c).chain t))
      ((ResolutionExistence.push sStar c).chain (ρ.triple g t))) →
    (
      (∀ g : H, Even (ρ.gr g)) ∨
        ((∀ (T U V : FlowTriple P), ProdDatum T U V → (ResolutionExistence.push sStar c).chain U = 0 ∨ (ResolutionExistence.push sStar c).chain V = 0) ∧
          (∀ (T X : FlowTriple P), FaceDatum T X → (ResolutionExistence.push sStar c).chain X = 0))) →
    ∃ (r : W.CofibrantReplacement)
      (a : ∀ (g : H) (t : FlowTriple P), r.Q.obj t ⟶ r.Q.obj (ρ.triple g t))
      (l : Resolution.ChainSystemData r.Q FreeResolution.cochainDegree),
      (
      (∀ t, HEq (a 1 t) (𝟙 (r.Q.obj t))) ∧
      (∀ g h t, HEq (a (g * h) t) (a h t ≫ a g (ρ.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
        r.Q.toFModuleData.faceMap d ≫ a g T = a g U ≫ r.Q.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
        r.Q.toFModuleData.prodMap d ≫ a g T = (a g U ⊗ a g V) ≫ r.Q.toFModuleData.prodMap d')) ∧
      (∀ g t, r.π.app t ≫ b g t = a g t ≫ r.π.app (ρ.triple g t)) ∧
      (∀ t, ((r.π.app t).f (FreeResolution.cochainDegree t)).hom (l.chain t) =
        ((sStar.app t).f (FreeResolution.cochainDegree t)).hom (c.chain t)) ∧
      (∀ g t, HEq (((a g t).f (FreeResolution.cochainDegree t)).hom (l.chain t))
        (l.chain (ρ.triple g t)))) :=
  ⟨@constantModule, @totalCofibrant, @ordinary, @replacementLift⟩

end ImplicitAtlas.Full.EQ.MFReplacementLift
